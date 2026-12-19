-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ReservoirBound

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


open Fusion Bulk

/-- The order parameter uses no data from the physical random graph. -/
def gameValue {p : ℕ} (d : ℝ≥0) (F : Table κ p) : ℝ :=
  liminf (upperValue d F) atTop

/-- Equality in the two-player variational formula, for any reversible
and permutation-invariant finite log table in this model. -/
theorem poisson_formula {p : ℕ} {d : ℝ≥0} {F : Table κ p}
    (hd : 0 < d) (hs : Bulk.Symmetric F) (hr : Reversible F) :
    Tendsto (upperValue d F) atTop (𝓝 (gameValue d F)) ∧
    Tendsto (fun n => poissonGraph d F n/n) atTop (𝓝 (gameValue d F)) := by
  have hv := value_limit hs hr hd
  rw [gameValue,hv.liminf_eq]
  exact ⟨hv,graph_limit hs hr hd⟩

/-- Arity is p+1. Both odd and even arities. Uniform spin prior. -/
theorem signed_formula (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (β : ℝ) :
    let F := signedTable p β
    Tendsto (upperValue d F) atTop (𝓝 (gameValue d F)) ∧
    Tendsto (fun n => poissonGraph d F n/n) atTop (𝓝 (gameValue d F)) :=
  poisson_formula hd (signed_symmetric p β) (signed_reversible p β)

/-- Counting measure convention, directly in terms of the public
DilutedSpinGlass.pressure definition and the explicit signed model. -/
theorem counting_formula (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (β : ℝ) :
    Tendsto (OAI.DilutedSpinGlass.pressure (OddLower.model (p+1) d β))
      atTop (𝓝 (Real.log 2 + gameValue d (signedTable p β))) := by
  refine ((signed_formula p hd β).2.const_add (Real.log 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (signed_identity p d β hn).symm

theorem cubic_formula {d : ℝ≥0} (hd : 0 < d) (β : ℝ) :
    Tendsto (OAI.DilutedSpinGlass.pressure (OddLower.model 3 d β))
      atTop (𝓝 (Real.log 2 + gameValue d (signedTable 2 β))) :=
  counting_formula 2 hd β

#print axioms poisson_formula
#print axioms signed_formula
#print axioms counting_formula
#print axioms cubic_formula

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
