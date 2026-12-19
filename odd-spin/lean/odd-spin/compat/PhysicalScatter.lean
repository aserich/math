-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PhysicalNet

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

variable {p L N : ℕ}

lemma scatter_eq (F : Table κ p) (r : ℕ → ℝ≥0) (N : ℕ) (u : Kind L → ℝ) :
    (experiment F r N u).scatter = physicalShapeDeviation (make F r) N L u := by
  let M := make F r
  let V := readVector (M.read L N)
  let A := fun i : Labels L (Site N) => Alphabet i.1.1
  let T := rootTower (M.tower L N)
    (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
  have he : (fun z : Roots L N => (bulkNet F u z).T) = T := by
    funext z
    let x := rootArray z.2.2.1 z.2.2.2
    let E := realized (clause (N := max N 1) F) z.2.1
    change tilt _ (located u x).tower (gridExponents L) ((located u x).score E) = _
    rw [log_eq,tower_eq]; rfl
  have hv : (fun (z : Roots L N) y i => spin ((bulkNet F u z).V y i)) =
      rootVector (A := A) (Y := ℝ) (X := ℝ) (M := N) V := by
    funext z y i
    change FinitePath ((M.Ω L N) × Row (A := A) (rootArray z.2.2.1 z.2.2.2)) (L+1) at y
    unfold rootVector
    rw [physical_eq_fst]; rfl
  funext S
  refine Eq.trans (congrArg (fun U => shapeDeviation (P M L N) (fun z => (bulkNet F u z).α)
    S U (fun z y i => spin ((bulkNet F u z).V y i))) he) ?_
  exact congrArg (fun V => shapeDeviation (P M L N) (fun z => (bulkNet F u z).α) S T V) hv

lemma sample_eq (F : Table κ p) (r : ℕ → ℝ≥0) (N : ℕ) (u : Kind L → ℝ) (z : Roots L N) :
    Flexible.sample (make F r) L N u z =
      (decorate u z.2.2).free (realized (clause F) z.2.1) := by
  unfold decorate
  rw [row_eq]; rfl

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
