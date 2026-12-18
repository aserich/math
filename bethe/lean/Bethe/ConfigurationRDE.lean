module
public import Bethe.SampleLimit

@[expose] public section
namespace Bethe.CM.Empirical
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

variable {C : ℕ → Config} {W c : ℝ} {D : Data W} [D.Positive] (h : Empirical C D)
    (K : Fields D) (hc : 0 < c)
include h

/-- Theorem 8, uniform configuration models. The same maximizing law
gives both convergence statements for the original partition function. -/
theorem configuration_model :
    ∃ ξ : Law, D.R c ξ = ξ.μ ∧
      D.J c ξ = D.limitTree.bethe c + D.correction ∧
      (∀ η : Law, D.R c η = η.μ → D.J c η ≤ D.J c ξ) ∧
      InMean C K hc (D.J c ξ) ∧ InProbability C K hc (D.J c ξ) := by
  obtain ⟨ξ,he,hj,hm⟩ := D.maximizing_law hc
  refine ⟨ξ,he,hj,hm,?_⟩
  rw [hj]
  exact ⟨h.limit_mean K hc,(h.limit_mean K hc).prob⟩

end
end Bethe.CM.Empirical
