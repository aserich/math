-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PoissonImage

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

variable {p N : ℕ}

abbrev Mark (κ : Type) (N p : ℕ) := κ × (Fin p → Fin N)

def clause (F : Table κ p) (a : Mark κ N (p+1)) : Energy N :=
  fun σ => F a.1 (σ ∘ a.2)

def arriving (F : Table κ p) (j : Fin (p+1)) (a : Mark κ N p) : Energy (N+1) :=
  fun σ => F a.1 (join j (σ 0) (fun l => σ (a.2 l).succ))

def clauseLaw (N : ℕ) [NeZero N] (F : Table κ p) :=
  pair.asProbability (clause (N := N) F)

def arrivalLaw (N : ℕ) [NeZero N] (F : Table κ p) (j : Fin (p+1)) :=
  pair.asProbability (arriving (N := N) F j)

variable [NeZero N]

def distribution (N : ℕ) [NeZero N] (F : Table κ p) (r : ℝ≥0) :=
  compoundPoisson r (clauseLaw N F).toMeasure

def cloud (N : ℕ) [NeZero N] (F : Table κ p) (j : Fin (p+1)) (r : ℝ≥0) :=
  compoundPoisson r (arrivalLaw N F j).toMeasure

instance dist_prob (F : Table κ p) (r : ℝ≥0) : IsProbabilityMeasure (distribution N F r) := by
  unfold distribution; infer_instance

instance cloud_prob (F : Table κ p) (j : Fin (p+1)) (r : ℝ≥0) :
    IsProbabilityMeasure (cloud N F j r) := by
  unfold cloud; infer_instance

lemma dist_first (N : ℕ) [NeZero N] (F : Table κ p) (r : ℝ≥0) :
    Integrable id (distribution N F r) :=
  compoundPoisson_integrable_id _ _ (finite_first _ _)

lemma cloud_first (N : ℕ) [NeZero N] (F : Table κ p) (j : Fin (p+1)) (r : ℝ≥0) :
    Integrable id (cloud N F j r) :=
  compoundPoisson_integrable_id _ _ (finite_first _ _)

lemma dist_eval (F : Table κ p) (r : ℝ≥0) {f : Energy N → ℝ} (h : LipschitzWith 1 f) :
    (∫ E, f E ∂distribution N F r) = ∫ k, (turns k).expect (fun e =>
      FiniteLaw.uniform.expect (fun i => f (separate F e i))) ∂poissonMeasure r := by
  rw [distribution,clauseLaw,finite_poisson _ _ _ _ h]
  apply integral_congr_ae; apply ae_of_all; intro k
  simp only [pair,FiniteLaw.expect_pi_bind,FiniteLaw.pi_uniform,turns]
  refine FiniteLaw.expect_congr _ fun e => ?_
  refine Eq.trans (uniform_curry (fun i : Fin k → Fin (p+1) → Fin N =>
    f (∑ l, clause F (e l,i l)))).symm ?_
  apply FiniteLaw.expect_congr; intro i
  apply congrArg f; funext σ
  rw [Finset.sum_apply]; rfl

lemma cloud_eval (F : Table κ p) (j : Fin (p+1)) (r : ℝ≥0)
    {f : Energy (N+1) → ℝ} (h : LipschitzWith 1 f) :
    (∫ E, f E ∂cloud N F j r) = ∫ k, (turns k).expect (fun e =>
      FiniteLaw.uniform.expect (fun i => f (incident F j e i))) ∂poissonMeasure r := by
  rw [cloud,arrivalLaw,finite_poisson _ _ _ _ h]
  apply integral_congr_ae; apply ae_of_all; intro k
  simp only [pair,FiniteLaw.expect_pi_bind,FiniteLaw.pi_uniform,turns]
  refine FiniteLaw.expect_congr _ fun e => ?_
  refine Eq.trans (uniform_curry (fun i : Fin k → Fin p → Fin N =>
    f (∑ l, arriving F j (e l,i l)))).symm ?_
  apply FiniteLaw.expect_congr; intro i
  apply congrArg f; funext σ
  rw [Finset.sum_apply]; rfl

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
