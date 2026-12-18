module
public import Bethe.CutOrder

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n r i j R : ℕ} {a b c W t : ℝ} {x y : T.V → ℝ}
    {v : T.V} {A B : T.Omit N}

theorem min_sum (s : Finset ℕ) {f g : ℕ → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    min (∑ i ∈ s, f i) 1 ≤ ∑ i ∈ s, min (g i) 1 := by
  by_cases he : ∃ i ∈ s, 1 ≤ g i
  · obtain ⟨i,hi,hh⟩ := he
    exact (min_le_right _ _).trans ((min_eq_right hh).symm.trans_le
      (single_le_sum (f:=fun i => min (g i) 1) (fun j hj => le_min (hg j hj) zero_le_one) hi))
  exact (min_le_left _ _).trans (sum_le_sum fun i hi =>
    le_min (h i hi) ((h i hi).trans (le_of_not_ge (fun hh => he ⟨i,hi,hh⟩))))

structure Propagation (Z : T.Mask) (f : T.V → ℕ → ℝ) (g : T.V → ℝ) : Prop where
  meas : T.Messages f
  unit : ∀ v i, UnitProb (f v i)
  int : Integrable g T.μ
  nn : ∀ᵐ v ∂T.μ, 0 ≤ g v
  cap : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, f v i ≤ g v
  spread : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, (∀ j ∈ (T.ports v).erase i, ¬Z.use v j) →
    f v i ≤ ∑ j ∈ (T.ports v).erase i, T.flip f v j

namespace Omit

def switched (A B : T.Omit N) : T.Mask where
  use v i := B.drop v i ∧ ¬A.drop v i
  test i := (B.test i).inter (A.test i).compl
  rev v i hi := and_congr (B.rev v i hi) (not_congr (A.rev v i hi))

def change (A B : T.Omit N) (c W : ℝ) (x y : T.V → ℝ) (v : T.V) (i : ℕ) :=
  min |B.out c W y v i - A.out c W x v i| 1

variable (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : (A.net c W).Wins c x) (hy : (B.net c W).Greatest c y)

include hab hc hW hf hx hy

theorem signal_cap :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, ¬(A.switched B).use v i →
      B.signal c W y v i - A.signal c W x v i ≤
        T.flip (B.out c W y) v i - T.flip (A.out c W x) v i := by
  filter_upwards [T.ae_move (out_mono hab hc hW hf hx hy)] with v h i hi hs
  have hh : T.flip (A.out c W x) v i ≤ T.flip (B.out c W y) v i :=
    h i hi _ (T.incidence _ _ hi)
  by_cases ha : A.drop v i
  · rw [signal,signal,ite_eq_left ha,ite_eq_left (hab v i hi ha),sub_self]
    exact sub_nonneg.mpr hh
  have hb : ¬B.drop v i := fun e => hs ⟨e,ha⟩
  have ha' : ¬A.drop (T.move v i) (T.back v i) := mt (A.rev _ _ hi).mpr ha
  have hb' : ¬B.drop (T.move v i) (T.back v i) := mt (B.rev _ _ hi).mpr hb
  simp only [signal,receive,flip,out,ite_eq_right ha,ite_eq_right hb,
    ite_eq_right ha',ite_eq_right hb'] at hh ⊢
  rcases hh.eq_or_lt with he|hl
  · rw [he,sub_self,sub_self]
  exact (g_strict hc (T.hw _ _) hl).le

theorem propagates :
    Propagation (A.switched B) (A.change B c W x y) (B.depth c W y - A.depth c W x) where
  meas i := (continuous_abs.measurable.comp ((B.out_m hc (B.original hy.1.1) W i).sub
    (A.out_m hc (A.original hx.1) W i))).min measurable_const
  unit _ _ := ⟨le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
  int := (B.depth_int hc hW hf (B.original hy.1.1)).sub (A.depth_int hc hW hf (A.original hx.1))
  nn := (depth_mono hab hc hW hf hx hy).mono fun _ he => sub_nonneg.mpr he
  cap := by
    filter_upwards [A.depth_balance hc hW hf hx,B.depth_balance hc hW hf hy.1,
      out_mono hab hc hW hf hx hy,signal_mono hab hc hW hf hx hy] with v h₁ h₂ h₃ h₄ i hi
    rw [change,abs_of_nonneg (sub_nonneg.mpr (h₃ i hi)),Pi.sub_apply]
    exact (min_le_left _ _).trans (by linarith only [h₁ i hi,h₂ i hi,h₄ i hi])
  spread := by
    filter_upwards [A.out_eq hc hW hf hx,B.out_eq hc hW hf hy.1,
      out_mono hab hc hW hf hx hy,signal_cap hab hc hW hf hx hy] with v h₁ h₂ h₃ h₄ i hi ht
    rw [change,abs_of_nonneg (sub_nonneg.mpr (h₃ i hi)),h₁ i hi,h₂ i hi,
      add_sub_add_left_eq_sub,← sum_sub_distrib]
    refine min_sum _ (g:=fun j => |T.flip (B.out c W y) v j - T.flip (A.out c W x) v j|)
      (fun j hj => ?_) (fun _ _ => abs_nonneg _)
    exact (h₄ j (mem_of_mem_erase hj) (ht j hj)).trans (le_abs_self _)

end Omit
end
end Bethe.Tree
