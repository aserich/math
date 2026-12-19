-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PhysicalCost

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p L N : ℕ} {B : ℝ} {I : ℕ → Type} [∀ k,Fintype (I k)] [∀ k,DecidableEq (I k)]
    {Q : Tests κ I L}

/-- Conditional expectation given the entire graph and probe row. -/
def drawValue (x : Net L N) (Q : Tests κ I L) (k : ℕ) :=
  FiniteLaw.uniform.expect (fun c => (turns k).expect (fun e => togetherAvg (Q k e c) x))

lemma draw_bound (h : Limited Q B) (x : Net L N) (k : ℕ) :
    |drawValue x Q k| ≤ B + B*k :=
  FiniteLaw.abs_expect_le _ fun _ => FiniteLaw.abs_expect_le _ fun _ =>
    together_bound (h _ _ _) _

lemma actual_value (h : Limited Q B) (X : Experiment L N) (k : ℕ) :
    actual X Q k = ∫ z, drawValue (X.net z) Q k ∂X.μ := by
  rw [actual,← coin_mean]
  unfold drawValue
  rw [FiniteLaw.integral_expect _ _ (fun z c =>
    (turns k).expect (fun e => togetherAvg (Q k e c) (X.net z)))
    (fun c => X.integrable (fun x => (turns k).expect (fun e => togetherAvg (Q k e c) x))
      (B+B*k) (fun _ => FiniteLaw.abs_expect_le _ (fun _ => together_bound (h _ _ _) _)))]
  exact FiniteLaw.expect_congr _ fun c =>
    (FiniteLaw.integral_expect _ _ (fun z e => togetherAvg (Q k e c) (X.net z))
      (fun e => X.integrable _ _ (together_bound (h _ _ _)))).symm

lemma draw_eq (D : Decor L (max N 1)) (E : Energy (max N 1)) (Q : Tests κ I L) (k : ℕ) :
    drawValue (D.sampled E) Q k = localValue D E Q k - D.free E := by
  have he (c e) := funext (D.insertion E (Q k e c))
  simp only [drawValue,togetherAvg,he,FiniteLaw.expect_sub,FiniteLaw.expect_const,
    localValue]

lemma result_draw (h : Limited Q B) (X : Experiment L N) (s : ℝ≥0) :
    result X s Q = ∫ z, ∫ k, drawValue (X.net z) Q k ∂poissonMeasure s ∂X.μ := by
  have hm : Measurable (fun z : X.Z × ℕ => drawValue (X.net z.1) Q z.2) :=
    measurable_from_prod_countable_left (fun k => X.observable (fun x => drawValue x Q k))
  have hi : Integrable (fun z : X.Z × ℕ => drawValue (X.net z.1) Q z.2)
      (X.μ.prod (poissonMeasure s)) := by
    apply (((integrable_const B).add ((poisson_integrable_count s).const_mul B)).comp_snd X.μ).mono'
      hm.aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact draw_bound h _ _
  rw [result]
  simp_rw [actual_value h]
  exact (integral_integral_swap hi).symm

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
