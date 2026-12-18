module
public import Selection.MarkDensity
public import Selection.CloudEntropy

/-! Marginalization, the exact Mathlib KL and the posterior entropy. -/
@[expose] public section
open Real MeasureTheory Selection InformationTheory
open scoped ENNReal
noncomputable section
namespace Sparse.Process

variable {X S : Type} [MeasurableSpace X] {ξ : Measure X}
  {v : X → S → ℝ} {L : Rate S} {b : ℝ} {f : X → ℝ}

theorem tilt_divergence [IsProbabilityMeasure ξ] (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable f ξ) (hu : (∫ x, f x ∂ξ) = 1)
    (hl : Integrable (fun x => f x * log (f x)) ξ) :
    klDiv (tiltMeasure ξ f) ξ = ENNReal.ofReal (∫ x, f x * log (f x) ∂ξ) := by
  have hp : IsProbabilityMeasure (tiltMeasure ξ f) :=
    ⟨by rw [tilt_apply hi hn MeasurableSet.univ,Measure.restrict_univ,hu,ENNReal.ofReal_one]⟩
  have hm := hf.ennreal_ofReal
  have he : (fun x => llr (tiltMeasure ξ f) ξ x * (ENNReal.ofReal (f x)).toReal) =ᵐ[ξ]
      fun x => f x * log (f x) := by
    filter_upwards [Measure.rnDeriv_withDensity ξ hm] with x hx
    dsimp only [llr_def,tiltMeasure]
    rw [hx,ENNReal.toReal_ofReal (hn x),mul_comm]
  have hll : Integrable (llr (tiltMeasure ξ f) ξ) (tiltMeasure ξ f) :=
    (integrable_withDensity_iff hm (Filter.Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)).mpr (hl.congr he.symm)
  rw [klDiv_of_ac_of_integrable (μ := tiltMeasure ξ f) (withDensity_absolutelyContinuous _ _) hll,
    probReal_univ,probReal_univ,add_sub_cancel_right]
  congr 1
  rw [tiltMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (he.mono fun x hx => (mul_comm _ _).trans hx)

variable [Fintype S]
def mixture (p : Selection.Dist S) (ξ : Measure X) (v : X → S → ℝ) :=
  ∑ i, ENNReal.ofReal (p i) • poisson (tiltMeasure ξ fun x => v x i)

variable [IsFiniteMeasure ξ] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]

theorem Realizes.marginal (r : Realizes ξ v L) (hl : Regular L) (p : Selection.Dist S) :
    mixture p ξ v = tiltMeasure (poisson ξ) (fun s => total (weights L v p s)) := by
  unfold mixture
  simp_rw [r.conditional hl]
  ext E he
  rw [sum_apply]
  simp only [tiltMeasure,smul_apply,withDensity_apply _ he,smul_eq_mul]
  have hm (i : S) : Measurable (fun s => ENNReal.ofReal (weights L v 1 s i)) :=
    (r.measurable 1 (continuous_apply i)).ennreal_ofReal
  simp_rw [← lintegral_const_mul _ (hm _)]
  have hh (i : S) : Measurable (fun y => ENNReal.ofReal (p i) * ENNReal.ofReal (weights L v 1 y i)) :=
    measurable_const.mul (hm i)
  rw [← lintegral_finsetSum _ (fun i _ => hh i)]
  refine lintegral_congr fun s => ?_
  rw [total,ENNReal.ofReal_sum_of_nonneg (fun _ _ => r.nonnegative p.nn s _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_mul (p.nn i)]
  simp [weights,mul_assoc]

theorem Realizes.normalized (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S) :
    (∫ s, total (weights L v p s) ∂poisson ξ) = 1 := by
  rw [r.observe_eq hl growth_total,hl.observe_total,total_dist]

/-- The probability law is a mixture of Poisson laws of intensities v_i dξ. -/
theorem Realizes.divergence (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S) :
    klDiv (mixture p ξ v) (poisson ξ) = ENNReal.ofReal (cost p L) := by
  rw [r.marginal hl.toRegular p,tilt_divergence (show Measurable (fun s => total (weights L v p s)) from r.measurable p total_ct)
    (fun s => total_nn (r.nonnegative p.nn s)) (r.integrable hl growth_total p)
    (r.normalized hl p) (r.integrable hl growth_score p)]
  exact congrArg ENNReal.ofReal (r.observe_eq hl growth_score p)

theorem Realizes.posterior_test (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S)
    {g : Selection.Dist S → ℝ} (hg : Continuous g) :
    (∫ s, g (posterior p (weights L v p s)) ∂mixture p ξ v) = av (update p L) g := by
  rw [r.marginal hl.toRegular p,tiltMeasure,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun s => total (weights L v p s)) from r.measurable p total_ct).ennreal_ofReal (Filter.Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top),hl.update_test p hg,← r.observe_eq hl (growth_weighted p hg)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [Function.comp_apply,smul_eq_mul]
  rw [ENNReal.toReal_ofReal (total_nn (r.nonnegative p.nn y)),
    weighted_eq p g (r.nonnegative p.nn y)]

theorem Realizes.entropy_chain (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S) :
    entropy p - (∫ s, entropy (posterior p (weights L v p s)) ∂mixture p ξ v) =
      known p L - (klDiv (mixture p ξ v) (poisson ξ)).toReal := by
  rw [r.posterior_test hl p entropy_ct,hl.cloud_entropy,r.divergence hl p,
    ENNReal.toReal_ofReal (hl.cost_nn p)]
  ring
end Sparse.Process
