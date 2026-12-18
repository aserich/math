import Selection.Nonnegative
open Selection Real Finset MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Sparse.Side
variable {Q : Type} [Fintype Q] {b : ℝ}

def denom (Q : Type) [Fintype Q] (b : ℝ) := ((Fintype.card Q:ℝ)+1)*b
def embed (hb : 1 ≤ b) (v : box Q 0 b) : Selection.Dist (Option Q) := by
  let f := fun i => v.val i / denom Q b
  have hp : 0 < b := zero_lt_one.trans_le hb
  have hd : 0 < denom Q b := by unfold denom;positivity
  have hs : ∑ i, f i ≤ 1 := by
    unfold f
    rw [← sum_div,div_le_iff₀ hd]
    refine (sum_le_sum (fun i _ => (v.property i).2)).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,denom]
    linarith
  refine ⟨fun i => i.elim (1-∑ j, f j) f,?_,?_⟩
  · rintro (_|i)
    · exact sub_nonneg.mpr hs
    · exact div_nonneg (v.property i).1 hd.le
  · rw [Fintype.sum_option]
    exact sub_add_cancel _ _

theorem embed_ct (hb : 1 ≤ b) : Continuous (embed (Q:=Q) hb) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro (_|i)
  · exact continuous_const.sub (continuous_finsetSum univ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).div_const _)
  · exact ((continuous_apply i).comp continuous_subtype_val).div_const _

def readback (b : ℝ) (p : Selection.Dist (Option Q)) (i : Q) := p (some i) * denom Q b

theorem readback_ct (b : ℝ) : Continuous (readback (Q:=Q) b) :=
  continuous_pi fun i => (Selection.Dist.continuous_apply (some i)).mul continuous_const

theorem restore (hb : 1 ≤ b) (v : box Q 0 b) : readback b (embed hb v) = v.val := by
  have hp : 0 < b := zero_lt_one.trans_le hb
  have hd : 0 < denom Q b := by unfold denom;positivity
  funext i
  exact div_mul_cancel₀ _ hd.ne'

theorem represent (hb : 1 ≤ b) (ξ : Measure (box Q 0 b)) [IsFiniteMeasure ξ] :
    ∃ L : Rate Q, Valid L b ∧ ∀ f, Continuous f → L f = ∫ v, f v.val ∂ξ := by
  by_cases hz : ξ Set.univ = 0
  · have hh := Measure.measure_univ_eq_zero.mp hz
    exact ⟨0,Valid.zero hb,fun f _ => by simp [hh]⟩
  let ρ := (ξ Set.univ)⁻¹ • ξ
  have hi : IsProbabilityMeasure ρ :=
    ⟨by simp [ρ,ENNReal.inv_mul_cancel hz (measure_ne_top ξ _)]⟩
  let μ : Trial (Option Q) := ⟨ρ.map (embed hb),(Measure.isProbabilityMeasure_map_iff
    (embed_ct hb).measurable.aemeasurable).mpr hi⟩
  let L : Rate Q := ξ.real Set.univ • push (av μ) (readback b)
  have he (f : (Q → ℝ) → ℝ) (hf : Continuous f) : L f = ∫ v, f v.val ∂ξ := by
    change ξ.real Set.univ * (∫ p, (f ∘ readback b) p ∂ρ.map (embed hb)) = _
    rw [integral_map (embed_ct hb).measurable.aemeasurable
      (hf.comp (readback_ct b)).aestronglyMeasurable]
    simp only [Function.comp_apply,restore,ρ,integral_smul_measure,smul_eq_mul,
      Measure.real_def,ENNReal.toReal_inv,← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hz,measure_ne_top ξ _⟩),one_mul]
  refine ⟨L,⟨((av_reg μ).push_map (readback_ct b)).scale _,hb,?_⟩,he⟩
  intro f hf hp
  rw [he f hf]
  exact integral_nonneg fun v => hp _ v.property
end Sparse.Side
