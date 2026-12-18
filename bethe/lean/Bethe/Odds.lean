module
public import Bethe.Maximum

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Channel Filter Topology
open scoped Classical

variable {c w x y u v x' y' u' v' : ℝ}

def logOdds (c x : ℝ) := log (c*x/(1-x))

theorem exp_odds (hc : 0 < c) (hx : 0 < x) (hx' : x < 1) :
    exp (logOdds c x) = c*x/(1-x) :=
  exp_log (div_pos (mul_pos hc hx) (sub_pos.mpr hx'))

theorem spin_odds (hc : 0 < c) (hx : 0 < x) (hx' : x < 1) :
    spin c (logOdds c x) = x := by
  rw [spin,exp_odds hc hx hx']
  have h0 := sub_pos.mpr hx'
  field_simp
  ring

theorem odds_spin (hc : 0 < c) (x : ℝ) : logOdds c (spin c x) = x := by
  apply (spin_strict hc).injective
  exact spin_odds hc (spin_pos hc _) (spin_lt hc _)

theorem odds_nonneg (hc : 0 < c) (hx : Allowed c x) (h1 : x < 1) :
    0 ≤ logOdds c x := by
  apply (spin_strict hc).le_iff_le.mp
  rw [spin_zero,spin_odds hc (hx.pos hc) h1]
  exact hx.1

theorem site_support (hc : 0 < c) (b : ℝ) (hx : UnitProb x) (hy : 0 < y) (h1 : y < 1) :
    site c b x ≤ site c b y + (x-y)*(b-logOdds c y) := by
  have he := site_bound hc (logOdds c y) hx
  rw [site_spin hc,spin_odds hc hy h1] at he
  unfold site at *
  linarith only [he]

theorem floor_fit (hc : 0 < c) (w : ℝ) :
    Fit c w (floorProb c) (floorProb c) (floorProb c) (floorProb c) := by
  have he : M c w (floorProb c) (floorProb c) = plus w (floorProb c) :=
    congrArg (fun t => 1+w*t) (same_floor hc _)
  have hu := (floor_allowed hc).unit hc
  exact ⟨hu,hu,by rw [he],by rw [he]⟩

theorem floor_incoming (hc : 0 < c) (hw : 0 ≤ w) (hy : Allowed c y) :
    0 ≤ incoming c w (floorProb c) y := by
  have h := send_fit hc hw (hy.unit hc) ((floor_allowed hc).unit hc)
  exact shift_nn hc hw ⟨Fit.send_le hc hw (floor_fit hc w) h hy.1,h.hu.2⟩

theorem tendsto_spin {I : Type*} {l : Filter I} {f : I → ℝ}
    (hc : 0 < c) (ht : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => spin c (f i)) l (𝓝 (spin c x)) :=
  by
  have he := (Real.continuous_exp.tendsto x).comp ht
  exact he.div (he.add_const c) (by positivity)

/-- Two one-sided comparisons in the constrained interval. A maximizer
cannot lie at 1. The lower endpoint requires the sign of the response. -/
theorem equilibrium (hc : 0 < c) (hx : Allowed c x) (f : ℝ → ℝ)
    (hf : ContinuousWithinAt f (Set.Icc (floorProb c) 1) x)
    (ha : x = floorProb c → 0 ≤ f x)
    (hs : ∀ z, Allowed c z → z < 1 → 0 ≤ (x-z)*(f z-logOdds c z)) :
    x = spin c (f x) := by
  apply le_antisymm
  · by_contra! ht
    have hh : floorProb c < x := by
      rcases hx.1.eq_or_lt with h|h
      · exact (ht.not_ge (h.symm.trans_le ((spin_allowed hc (ha h.symm)).1))).elim
      exact h
    have hn : Set.Icc (floorProb c) 1 ∈ 𝓝[<] x :=
      mem_of_superset (Ico_mem_nhdsLT hh) fun _ h => ⟨h.1,h.2.le.trans hx.2⟩
    have hz := (tendsto_spin hc ((show Tendsto f _ _ from hf).mono_left (nhdsWithin_le_of_mem hn))).eventually_lt
      (show Tendsto (fun z => z) (𝓝[<] x) (𝓝 x) from tendsto_id.mono_left nhdsWithin_le_nhds) ht
    obtain ⟨z,hz,hz0,hz1⟩ := (hz.and (eventually_mem_set.mpr hn |>.and
      (eventually_mem_set.mpr (Ico_mem_nhdsLT hh)))).exists
    have h1 := hz1.2.trans_le hx.2
    have hp : f z < logOdds c z :=
      (spin_strict hc).lt_iff_lt.mp (hz.trans_eq (spin_odds hc (spin_pos hc _ |>.trans hz) h1).symm)
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr hz1.2) (sub_neg.mpr hp)).not_ge (hs z hz0 h1)
  by_contra! ht
  have hh := ht.trans (spin_lt hc _)
  have hn : Set.Icc (floorProb c) 1 ∈ 𝓝[>] x :=
    mem_of_superset (Ioc_mem_nhdsGT hh) fun _ h => ⟨hx.1.trans h.1.le,h.2⟩
  have hz := (show Tendsto (fun z => z) (𝓝[>] x) (𝓝 x) from tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt
    (tendsto_spin hc ((show Tendsto f _ _ from hf).mono_left (nhdsWithin_le_of_mem hn))) ht
  obtain ⟨z,hz,hz0,hz1⟩ := (hz.and (eventually_mem_set.mpr hn |>.and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hh)))).exists
  have h1 := hz.trans (spin_lt hc _)
  have hp : logOdds c z < f z := (spin_strict hc).lt_iff_lt.mp
    ((spin_odds hc ((hx.pos hc).trans hz1.1) h1).trans_lt hz)
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr hz1.1) (sub_pos.mpr hp)).not_ge (hs z hz0 h1)

end
end Bethe
