module
public import Bethe.Rounds
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable {c W ε δ : ℝ}

/-- Simultaneous modulus for rounding both the inputs and the trial marginals. -/
structure Scale (c W ε δ : ℝ) : Prop where
  pos : 0 < δ
  vertex : ∀ {b b' x x' : ℝ}, b ∈ Set.Icc (0:ℝ) W → b' ∈ Set.Icc (0:ℝ) W →
    UnitProb x → UnitProb x' → |b-b'| < δ → |x-x'| < δ → |site c b x - site c b' x'| ≤ ε
  edge : ∀ {w w' x x' y y' : ℝ}, w ∈ Set.Icc (0:ℝ) W → w' ∈ Set.Icc (0:ℝ) W →
    UnitProb x → UnitProb x' → UnitProb y → UnitProb y' →
    |w-w'| < δ → |x-x'| < δ → |y-y'| < δ →
    |K c w x y - K c w' x' y'| ≤ ε

theorem scale (hc : 0 < c) (W : ℝ) (hε : 0 < ε) : ∃ δ, Scale c W ε δ := by
  let I := Set.Icc (0:ℝ) W
  let J := Set.Icc (0:ℝ) 1
  have h1 : IsCompact I := isCompact_Icc
  have h2 : IsCompact J := isCompact_Icc
  have hs : Continuous (fun p : ℝ × ℝ => site c p.1 p.2) := by unfold site h;fun_prop
  have hk : ContinuousOn (fun p : ℝ × ℝ × ℝ => K c p.1 p.2.1 p.2.2) (I ×ˢ J ×ˢ J) := by
    intro p hp
    have ht := (continuous_id.tendsto p).mono_left (@nhdsWithin_le_nhds _ _ p (I ×ˢ J ×ˢ J))
    apply tendsto_K hc hp.1.1 hp.2.1 hp.2.2 ht.fst_nhds ht.snd_nhds.fst_nhds ht.snd_nhds.snd_nhds
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact ⟨hq.1.1,hq.2.1,hq.2.2⟩
  obtain ⟨a,ha,hs'⟩ := Metric.uniformContinuousOn_iff.mp
    ((h1.prod h2).uniformContinuousOn_of_continuous hs.continuousOn) ε hε
  obtain ⟨b,hb,hk'⟩ := Metric.uniformContinuousOn_iff.mp
    ((h1.prod (h2.prod h2)).uniformContinuousOn_of_continuous hk) ε hε
  refine ⟨min a b,lt_min ha hb,?_,?_⟩
  · intro b b' x x' ub ub' ux ux' db dx
    rw [← Real.dist_eq]
    refine (hs' (b,x) ⟨ub,ux⟩ (b',x') ⟨ub',ux'⟩ ?_).le
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨(lt_min_iff.mp db).1,(lt_min_iff.mp dx).1⟩
  intro w w' x x' y y' uw uw' ux ux' uy uy' dw dx dy
  rw [← Real.dist_eq]
  refine (hk' (w,x,y) ⟨uw,ux,uy⟩ (w',x',y') ⟨uw',ux',uy'⟩ ?_).le
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  exact ⟨(lt_min_iff.mp dw).2,(lt_min_iff.mp dx).2,(lt_min_iff.mp dy).2⟩

namespace Actions

def grid (hc : 0 < c) (N : ℕ) : Actions c where
  X := Fin (N+1)
  label i := max (floorProb c) (min 1 ((i.val:ℝ) / N))
  mono := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)))
  ok i := ⟨le_max_left _ _,max_le (floor_lt hc).le (min_le_left _ _)⟩

theorem net (hc : 0 < c) (hδ : 0 < δ) :
    ∃ (A : Actions c) (f : ℝ → A.X), Measurable f ∧ ∀ x, Allowed c x → |x-A.label (f x)| < δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hn : (0:ℝ) < N := (by positivity : (0:ℝ) < 1/δ).trans hN
  let g (k : ℕ) : (grid hc N).X := (⟨min N k, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (N+1))
  refine ⟨grid hc N,fun x => g ⌊x*N⌋₊,meas_discrete g (measurable_id.mul_const (N:ℝ)).nat_floor,?_⟩
  intro x hx
  have hd := Nat.floor_le (mul_nonneg (hx.pos hc).le hn.le)
  have hlt := Nat.lt_floor_add_one (x*N)
  have hm : ⌊x*N⌋₊ ≤ N := Nat.cast_le (α:=ℝ) |>.mp (hd.trans (mul_le_of_le_one_left hn.le hx.2))
  have hu := (div_le_iff₀ hn).mpr hd
  change |x - max (floorProb c) (min 1 ((↑(min N ⌊x*N⌋₊):ℝ) / N))| < δ
  rw [min_eq_right hm,min_eq_right (hu.trans hx.2),abs_of_nonneg (sub_nonneg.mpr (max_le hx.1 hu))]
  refine (sub_le_sub_left (le_max_right _ _) x).trans_lt ?_
  rw [sub_lt_comm,lt_div_iff₀ hn]
  have hh := (div_lt_iff₀ hδ).mp hN
  nlinarith only [hh,hlt]

end Actions
end
end Bethe
