module
public import Selection.Proposals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removing the likelihood cutoff in both moments under the planted law. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace Sparse.Process

theorem upper_log_sq {x : ℝ} (h : 1 ≤ x) : log x ^ 2 ≤ 4*x := by
  have hp := zero_lt_one.trans_le h
  have h1 := log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at h1
  have h2 : log x ^ 2 ≤ (2 * √x)^2 :=
    pow_le_pow_left₀ (log_nonneg h) (by linarith) _
  nlinarith [Real.sq_sqrt hp.le]

theorem weighted_log_sq {x : ℝ} (h : 0 ≤ x) : log x ^ 2 * x ≤ 4*(1+x^2) := by
  rcases h.eq_or_lt with he|hp
  · rw [← he]; norm_num
  rcases le_total x 1 with h1|h1
  · have hh := upper_log_sq (one_le_inv₀ hp |>.mpr h1)
    rw [log_inv,neg_sq] at hh
    have hu := mul_le_mul_of_nonneg_right hh hp.le
    rw [mul_assoc,inv_mul_cancel₀ hp.ne'] at hu
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (upper_log_sq h1) h]

variable {X S : Type} [MeasurableSpace X] {ξ : Measure X}
    {v : X → S → ℝ} {L : Rate S} {b : ℝ}
    [IsFiniteMeasure ξ] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] [Fintype S]

def density (p : Selection.Dist S) (L : Rate S) (v : X → S → ℝ) :=
  fun y => total (weights L v p y)

theorem Realizes.planted_prob (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S) :
    IsProbabilityMeasure (mixture p ξ v) := by
  constructor
  rw [r.marginal hl.toRegular p,tilt_apply (r.integrable hl growth_total p)
    (fun s => total_nn (r.nonnegative p.nn s)) MeasurableSet.univ,Measure.restrict_univ,
    r.normalized hl p,ENNReal.ofReal_one]

theorem Realizes.square (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S) :
    Integrable (fun y => log (density p L v y)^2) (mixture p ξ v) := by
  let z := density p L v
  have hm : Measurable z := r.measurable p total_ct
  rw [r.marginal hl.toRegular p]
  apply (integrable_withDensity_iff hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  have hi : Integrable (fun y => 4*(1+z y^2)) (poisson ξ) :=
    r.integrable hl (((growth_const 1).add growth_total_sq).left 4) p
  apply hi.mono' ((hm.log.pow_const 2).mul hm.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun y => ?_
  have h : 0 ≤ z y := total_nn (r.nonnegative p.nn y)
  change ‖log (z y)^2 * (ENNReal.ofReal (z y)).toReal‖ ≤ _
  rw [ENNReal.toReal_ofReal h,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact weighted_log_sq h

theorem Realizes.trueAv (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S)
    {f : ℝ → ℝ} (hf : BTest f) :
    (∫ y, f (density p L v y) ∂mixture p ξ v) = Selection.trueAv p L f := by
  have hm : Measurable (density p L v) := r.measurable p total_ct
  rw [r.marginal hl.toRegular p]
  refine Eq.trans (integral_withDensity_eq_integral_toReal_smul (μ:=poisson ξ)
    hm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (fun y => f (density p L v y))) ?_
  apply Eq.trans _ (r.observe_eq hl hf.truth p)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    have h : 0 ≤ density p L v y := total_nn (r.nonnegative p.nn y)
    dsimp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal h]
    rfl

def cutoff (k : ℕ) := (k:ℝ)+1

theorem cutoff_ge (k : ℕ) : 1 ≤ cutoff k := by unfold cutoff; simp

theorem cutoff_eventually {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k in atTop, clipLog (cutoff k) x = log x := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop x),
    ht.eventually (eventually_ge_atTop x⁻¹)] with k h h'
  have hg : 0 < cutoff k := zero_lt_one.trans_le (cutoff_ge _)
  have hc : x⁻¹ ≤ cutoff k := by unfold cutoff; linarith
  rw [clipLog,min_eq_left (show x ≤ cutoff k by unfold cutoff; linarith),
    max_eq_left ((inv_le_comm₀ hg hx).mpr hc)]

theorem cutoff_abs (k : ℕ) {x : ℝ} (hx : 0 < x) :
    |clipLog (cutoff k) x| ≤ |log x| := by
  rw [clipLog_formula (cutoff_ge k) hx,log_inv,abs_le]
  have hh := Real.log_nonneg (cutoff_ge k)
  exact ⟨le_max_of_le_left (le_min (neg_abs_le _) (by linarith [abs_nonneg (log x)])),
    max_le ((min_le_left _ _).trans (le_abs_self _)) (by linarith [abs_nonneg (log x)])⟩


theorem Realizes.truncated_limits (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S) :
    Tendsto (fun k => Selection.trueAv p L (clipLog (cutoff k))) atTop (𝓝 (cost p L)) ∧
    Tendsto (fun k => Selection.trueAv p L (fun x => clipLog (cutoff k) x ^2)) atTop
      (𝓝 (∫ y, log (density p L v y)^2 ∂mixture p ξ v)) := by
  let z := density p L v
  obtain ⟨hz,hi,he⟩ := Proposals.log_likelihood r hl p
  have hp : ∀ᵐ y ∂mixture p ξ v, 0 < z y :=
    hz.mono fun y hy => (total_nn (r.nonnegative p.nn y)).lt_of_ne (Ne.symm hy)
  have hc k := clipLog_bt (cutoff_ge k)
  have hm : Measurable z := r.measurable p total_ct
  have lim (x : ℝ) (hx : 0 < x) : Tendsto (fun k => clipLog (cutoff k) x) atTop (𝓝 (log x)) :=
    tendsto_const_nhds.congr' ((cutoff_eventually hx).mono fun _ h => h.symm)
  constructor
  · rw [← he]
    simp_rw [← fun k => r.trueAv hl p (hc k)]
    refine tendsto_integral_of_dominated_convergence _ (fun k =>
      ((hc k).ct.measurable.comp hm).aestronglyMeasurable) hi.norm ?_ ?_
    · exact fun k => hp.mono fun y hy => by simp only [Real.norm_eq_abs]; exact cutoff_abs k hy
    · exact hp.mono fun y hy => lim _ hy
  · simp_rw [← fun k => r.trueAv hl p (hc k).sq]
    refine tendsto_integral_of_dominated_convergence _ (fun k =>
      (((hc k).ct.measurable.comp hm).pow_const 2).aestronglyMeasurable)
      (r.square hl p) ?_ ?_
    · intro k
      filter_upwards [hp] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq_le_sq]
      exact cutoff_abs k hy
    · exact hp.mono fun y hy => (lim _ hy).pow 2

end Sparse.Process
