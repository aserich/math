-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ApproxLimit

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

/-! Cut off the number of modified clauses before taking the grid limit.
The cutoff is chosen from the count law alone. -/

def budget (B : ℝ) (K k : ℕ) := if K < k then 2*(B + B*k) else 0
def excess (r : ℝ≥0) (B : ℝ) (K : ℕ) := ∫ k, budget B K k ∂poissonMeasure r

lemma budget_le {B : ℝ} (hb : 0 ≤ B) (K k : ℕ) : |budget B K k| ≤ 2*B + 2*B*k := by
  unfold budget
  split
  · rw [abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  · rw [abs_zero]; positivity

lemma excess_limit (r : ℝ≥0) {B : ℝ} (hb : 0 ≤ B) :
    Tendsto (excess r B) atTop (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := poissonMeasure r)
    (F := budget B) (f := fun _ => 0) (l := atTop) (fun k => 2*B + 2*B*k)
    (Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun k => by rw [Real.norm_eq_abs]; exact budget_le hb n k)
    ((integrable_const _).add ((poisson_integrable_count _).const_mul _))
    (ae_of_all _ fun k => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      simp only [budget,not_lt.mpr hn,ite_false])
  rw [integral_zero] at hh
  exact hh

lemma tail_comparison (r : ℝ≥0) {B ε : ℝ} (hb : 0 ≤ B) (he : 0 ≤ ε) {K : ℕ}
    (ht : excess r B K ≤ ε) {f g : ℕ → ℝ}
    (hf : ∀ k, |f k| ≤ B + B*k) (hg : ∀ k, |g k| ≤ B + B*k)
    (hc : ∀ k ≤ K, |f k-g k| ≤ ε) :
    |(∫ k, f k ∂poissonMeasure r) - (∫ k, g k ∂poissonMeasure r)| ≤ 2*ε := by
  rw [← integral_sub (poisson_integrable_linear _ hf) (poisson_integrable_linear _ hg),
    ← Real.norm_eq_abs]
  have hi := poisson_integrable_linear r (budget_le hb K)
  refine (norm_integral_le_of_norm_le ((integrable_const ε).add hi) (ae_of_all _ ?_)).trans ?_
  · intro k
    rw [Real.norm_eq_abs,Pi.add_apply]
    unfold budget
    split
    · exact (abs_sub _ _).trans ((add_le_add (hf _) (hg _)).trans (by linarith))
    · next hk => rw [add_zero]; exact hc k (not_lt.mp hk)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const ε) hi,integral_const]
    simp only [probReal_univ,one_smul]
    unfold excess at ht
    linarith

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
