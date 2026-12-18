module
public import Bethe.OrderIdentity
public import Bethe.InfiniteBP
public import Mathlib.Data.EReal.Operations

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {A : Type} [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ}

/-- The site integral minus the nonnegative loss on unoriented edges.
The edge argument is the sum of *all* incident nonpositive scores. -/
def edgeLoss (μ : Measure A) (g : A → ℝ) :=
  ∫⁻ v, ENNReal.ofReal (-(g v / 2)) ∂μ

def extendedPair (μ : Measure A) (f g : A → ℝ) : EReal :=
  (((∫ v, f v ∂μ) : ℝ) : EReal) - (edgeLoss μ g : EReal)

theorem extendedPair_real (f : A → ℝ) (h : Integrable g μ) (hn : ∀ v, g v ≤ 0) :
    extendedPair μ f g =
      (((∫ v, f v ∂μ) + (∫ v, g v ∂μ)/2 : ℝ) : EReal) := by
  have hh : 0 ≤ᵐ[μ] fun v => -(g v/2) := Eventually.of_forall fun v =>
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hn v) (by norm_num))
  have hi : Integrable (fun v => -(g v/2)) μ := (h.div_const 2).neg
  rw [extendedPair,← EReal.coe_ennreal_toReal (show edgeLoss μ g ≠ ⊤ from hi.lintegral_lt_top.ne),
    edgeLoss,← integral_eq_lintegral_of_nonneg_ae hh hi.aestronglyMeasurable,integral_neg,
    integral_div,← EReal.coe_sub,sub_neg_eq_add]

theorem extendedPair_bottom (f : A → ℝ) (hm : Measurable g) (hn : ∀ v, g v ≤ 0)
    (h : ¬ Integrable g μ) : extendedPair μ f g = ⊥ := by
  have hh : 0 ≤ᵐ[μ] fun v => -(g v/2) := Eventually.of_forall fun v =>
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hn v) (by norm_num))
  have he : edgeLoss μ g = ⊤ := by
    by_contra ht
    have hi : Integrable (fun v => -(g v/2)) μ :=
      ⟨(hm.div_const 2).neg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hh).mpr
        (lt_top_iff_ne_top.mpr ht)⟩
    exact h (by simpa using hi.neg.mul_const 2)
  rw [extendedPair,he,EReal.coe_ennreal_top,EReal.sub_top]

theorem extendedPair_level (μ : Measure A) (f g : A → ℝ) (s : ℝ) :
    (s : EReal) ≤ extendedPair μ f g ↔
      s ≤ (∫ v, f v ∂μ) ∧ edgeLoss μ g ≤ ENNReal.ofReal ((∫ v, f v ∂μ)-s) := by
  by_cases ht : edgeLoss μ g = ⊤
  · rw [extendedPair,ht,EReal.coe_ennreal_top,EReal.sub_top]
    exact iff_of_false (not_le.mpr (EReal.bot_lt_coe _))
      (fun h => ENNReal.ofReal_ne_top (top_le_iff.mp h.2))
  rw [extendedPair,← EReal.coe_ennreal_toReal ht,← EReal.coe_sub,EReal.coe_le_coe_iff]
  constructor
  · intro h
    have hl := h.trans (sub_le_self _ ENNReal.toReal_nonneg)
    exact ⟨hl,(ENNReal.le_ofReal_iff_toReal_le ht (sub_nonneg.mpr hl)).mpr (by linarith)⟩
  rintro ⟨hl,hh⟩
  rw [ENNReal.le_ofReal_iff_toReal_le ht (sub_nonneg.mpr hl)] at hh
  linarith

end
end Bethe.Tree
