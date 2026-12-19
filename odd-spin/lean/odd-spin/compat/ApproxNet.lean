-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Buckets

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {L N : ℕ} (X : Experiment L N)

lemma recover_bin {n : ℕ} {z : X.Z} (h : X.record z ≤ n) :
    X.decode (X.bin n z) = X.net z := by
  simp only [Experiment.bin,min_eq_right h,Experiment.recovers]

lemma cost_of_tail (n : ℕ) {g : Net L N → ℝ} {B : ℝ} (h : ∀ x, |g x| ≤ B) :
    |(∫ z, g (X.net z) ∂X.μ) - (X.finite n).P.expect (fun a => g ((X.finite n).net a))| ≤
      B * tailMass X n := by
  have hm : Measurable (fun z => g (X.decode (X.bin n z))) :=
    (measurable_of_countable (fun i : Fin (n+1) => g (X.decode i))).comp (X.bin_meas n)
  have hi := Integrable.of_bound (μ := X.μ) hm.aestronglyMeasurable B
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact h _)
  have hh := Integrable.of_bound (μ := X.μ) (loss_meas X n).aestronglyMeasurable
    2 (ae_of_all _ (loss_bound X n))
  rw [finite_average,← integral_sub (X.integrable g B h) hi,tailMass,← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hh.const_mul B) (ae_of_all _ ?_)
  intro z
  rw [Real.norm_eq_abs]
  unfold loss
  by_cases hz : n < X.record z
  · rw [ite_eq_left hz,mul_two]
    exact (abs_sub _ _).trans (add_le_add (h _) (h _))
  · rw [ite_eq_right hz,recover_bin X (not_lt.mp hz),sub_self,abs_zero,mul_zero]

lemma real_approx {g : ℕ → Net L N → ℝ} {f : Net L N → ℝ} {B : ℝ}
    (h : ∀ n z, |g n z| ≤ B) (ht : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => (X.finite n).P.expect (fun a => g n ((X.finite n).net a))) atTop
      (𝓝 (∫ z, f (X.net z) ∂X.μ)) := by
  simp_rw [finite_average]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n =>
      ((measurable_of_countable (fun i : Fin (n+1) => g n (X.decode i))).comp
        (X.bin_meas n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact h _ _
  · refine ae_of_all _ fun z => (ht (X.net z)).congr' ?_
    filter_upwards [eventually_ge_atTop (X.record z)] with n hn
    rw [recover_bin X hn]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
