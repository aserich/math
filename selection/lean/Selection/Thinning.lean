module
public import Selection.MarkGraph

/-! Probability generating functionals of Poisson lists, with thinning
probabilities computed under the reference intensity. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace Sparse.Process

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {g f : X → ℝ}
structure Subunit (f : X → ℝ) : Prop where
  meas : Measurable f
  range : ∀ x, f x ∈ Set.Icc (0:ℝ) 1

theorem Subunit.prod (hf : Subunit f) (hg : Subunit g) :
    Subunit (fun x => f x * g x) :=
  ⟨hf.meas.mul hg.meas,fun x => ⟨mul_nonneg (hf.range x).1 (hg.range x).1,
    (mul_le_of_le_one_right (hf.range x).1 (hg.range x).2).trans (hf.range x).2⟩⟩

theorem Subunit.integrable (hf : Subunit f) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf.range x).1]
    exact (hf.range x).2)

def rejectAll (g : X → ℝ) (s : Sample X) := ∏ i, (1 - g (s.2 i))
def gen (μ : Measure X) (g : X → ℝ) := ∫ s, rejectAll g s ∂poisson μ

theorem Subunit.no_hit (hg : Subunit g) : Subunit (rejectAll g) := by
  constructor
  · apply measurable_sample
    intro k
    change Measurable fun xs : Fin k → X => ∏ i, (1-g (xs i))
    exact Finset.measurable_prod _ fun i _ =>
      measurable_const.sub (hg.meas.comp (measurable_pi_apply i))
  · intro s
    exact ⟨Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hg.range _).2,
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (hg.range _).2)
        (fun i _ => sub_le_self _ (hg.range _).1)⟩

theorem generation [IsFiniteMeasure μ] (hg : Subunit g) :
    gen μ g = exp (-(∫ x, g x ∂μ)) := by
  let a := ∫ x, 1-g x ∂μ
  have he : a = μ.real Set.univ - ∫ x, g x ∂μ := by
    simp [a,integral_sub (integrable_const _) hg.integrable,integral_const]
  have hi : Integrable (rejectAll g) (poisson μ) := hg.no_hit.integrable
  rw [gen,poisson,integral_sum_measure hi,
    show -(∫ x, g x ∂μ) = -μ.real Set.univ + a by linarith,
    exp_add, ← (exp_series a).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [term,integral_smul_measure,integral_map (inList_measurable k).aemeasurable
    hg.no_hit.meas.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  change _ * (∫ xs, ∏ i, (1-g (xs i)) ∂Measure.pi (fun _ : Fin k => μ)) = _
  rw [integral_fintype_prod_eq_pow (fun x => 1-g x),Fintype.card_fin]
  unfold a
  ring

def retention (μ ν : Measure X) (x : X) := min (μ.rnDeriv ν x).toReal 1
theorem retention_subunit (μ ν : Measure X) : Subunit (retention μ ν) :=
  ⟨(μ.measurable_rnDeriv ν).ennreal_toReal.min measurable_const,fun _ =>
    ⟨le_min ENNReal.toReal_nonneg zero_le_one,min_le_right _ _⟩⟩

theorem retention_eq [IsFiniteMeasure ν] (h : μ ≤ ν) :
    tiltMeasure ν (retention μ ν) = μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ h
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq μ ν
    (Measure.absolutelyContinuous_of_le h))
  filter_upwards [Measure.rnDeriv_le_one_of_le h,Measure.rnDeriv_lt_top μ ν] with x hx h'
  have he : (μ.rnDeriv ν x).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one
  exact (congrArg ENNReal.ofReal (min_eq_left he)).trans (ENNReal.ofReal_toReal h'.ne)

theorem cancellation [IsFiniteMeasure ν] (h : μ ≤ ν) (hf : Measurable f) :
    tiltMeasure (tiltMeasure ν f) (retention μ ν) = tiltMeasure μ f := by
  have hr := (retention_subunit μ ν).meas.ennreal_ofReal
  rw [tiltMeasure,tiltMeasure,← withDensity_mul _ hf.ennreal_ofReal hr,mul_comm,
    withDensity_mul _ hr hf.ennreal_ofReal]
  exact congrArg (fun m => tiltMeasure m f) (retention_eq h)

/-- The same retention probability works after any label-dependent tilt.
The test g is the probability of flagging an individual retained point. -/
theorem thinning [IsFiniteMeasure ν] (h : μ ≤ ν) (hf : Measurable f)
    (hi : IsFiniteMeasure (tiltMeasure ν f)) (hg : Subunit g) :
    gen (tiltMeasure ν f) (fun x => retention μ ν x * g x) = gen (tiltMeasure μ f) g := by
  have hr := retention_subunit μ ν
  have hs : IsFiniteMeasure (tiltMeasure μ f) := by
    rw [← cancellation h hf]
    exact tilt_finite hr.integrable fun x => (hr.range x).1
  rw [generation (hr.prod hg),generation hg, ← cancellation h hf]
  rw [tiltMeasure,tiltMeasure,integral_withDensity_eq_integral_toReal_smul
    hr.meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he x := ENNReal.toReal_ofReal (hr.range x).1
  simp only [he,smul_eq_mul]
end Sparse.Process
