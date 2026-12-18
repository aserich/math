import Experiments
open MeasureTheory ProbabilityTheory Finset Filter Real Selection Sockets
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
variable [DecidableEq X]

def finiteObs (n : ℕ) := draw (bins K n (mix K)) (average K n)

theorem finite_block (n : ℕ) : Block (finiteObs K n) (Fintype.card X) := by
  apply Block.drawn _ (by exact_mod_cast Fintype.card_pos (α:=X))
  · intro c i
    change (K i).real (cell K n c) / (mix K).real (cell K n c) ∈ Set.Icc (0:ℝ) (Fintype.card X)
    refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg,?_⟩
    by_cases h : (mix K).real (cell K n c) = 0
    · simp [h]
    apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))).mpr
    simpa [Measure.real_def,ENNReal.toReal_mul] using
      ENNReal.toReal_mono (by finiteness) (domination K i (cell K n c))
  intro i
  refine Eq.trans ?_ ((quantized K n i).one)
  apply sum_congr rfl
  intro c _
  change (mix K).real (cell K n c) *
    ((K i).real (cell K n c) / (mix K).real (cell K n c)) = (K i).real (cell K n c)
  by_cases h : (mix K).real (cell K n c) = 0
  · have hh := ac K i ((measureReal_eq_zero_iff (measure_ne_top (mix K) _)).mp h)
    simp [Measure.real_def,hh]
  exact mul_div_cancel₀ _ h

theorem split (n : ℕ) {f : (X → ℝ) → ℝ} (hf : Continuous f) :
    full K f = ∑ c, ∫ y in cell K n c, f (likelihood K y) ∂mix K := by
  rw [full_eval K hf,← integral_iUnion_fintype (cell_meas K n) _
    (fun _ => (integrable_test K hf).integrableOn)]
  · have h : (⋃ c, cell K n c) = Set.univ := by ext; simp [cell]
    rw [h,setIntegral_univ]
  intro c d h
  exact Set.disjoint_left.mpr fun _ hc hd => h (Eq.trans (Eq.symm hc) hd)

omit [DecidableEq X] in
theorem int_vector : Integrable (likelihood K) (mix K) := by
  obtain ⟨C,hC⟩ := (compact_box X 0 (Fintype.card X)).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  exact Integrable.of_bound (measurable_likelihood K).aestronglyMeasurable C
    ((bounded K).mono fun _ hy => hC _ hy)

theorem coarser (n : ℕ) : Finer (finiteObs K n) (full K) := by
  intro f hf
  rw [split K n hf.ct]
  apply sum_le_sum
  intro c _
  let s := cell K n c
  change (mix K).real s * f (average K n c) ≤ ∫ y in s, f (likelihood K y) ∂mix K
  by_cases h : mix K s = 0
  · simp [Measure.real_def,h,Measure.restrict_eq_zero.mpr h]
  have hi : IntegrableOn (likelihood K) s (mix K) := (int_vector K).integrableOn
  have he : average K n c = (⨍ y in s, likelihood K y ∂mix K) := by
    rw [setAverage_eq]
    funext i
    have hg : (∫ y in s, likelihood K y ∂mix K) i = (K i).real s :=
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : X => ℝ) i).integral_comp_comm hi).symm.trans
        (mass K s i)
    simp only [Pi.smul_apply,smul_eq_mul,hg]
    exact div_eq_inv_mul _ _
  have hb : ∀ᵐ y ∂(mix K).restrict s, likelihood K y ∈ Set.Ici 0 :=
    ae_restrict_of_ae ((bounded K).mono fun _ hy => box_nn hy)
  have hg := hf.cv.map_set_average_le hf.ct.continuousOn isClosed_Ici h
    (measure_ne_top _ _) hb hi (integrable_test K hf.ct).integrableOn
  rw [← he,setAverage_eq,smul_eq_mul,← div_eq_inv_mul] at hg
  rw [mul_comm]
  exact (le_div_iff₀ (lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)))).mp hg
end Codes.Channel
