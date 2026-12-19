-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PressureRate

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

variable {p l L N : ℕ} [NeZero N] {F : Table κ p}

lemma rootCount_bound (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r : ℝ≥0) (l : ℕ) :
    |rootCount N F u r l| ≤ |graphMean F r N| + 1*l := by
  rw [one_mul]
  exact abs_integral_le_bound_ae _ (ae_of_all _ fun w => average_row _ _ _ _ _)

lemma shiftCount_bound (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r : ℝ≥0) (l : ℕ) :
    |shiftCount N F u r l| ≤ |graphMean F r (N+1)| + 1*l := by
  rw [one_mul]
  apply abs_integral_le_bound_ae; apply ae_of_all; intro z
  dsimp only [located]
  rw [lift_row]
  exact average_row _ _ _ _ _

lemma total_move (F : Table κ p) (u : Kind L → ℝ) (r s : ℝ≥0) :
    |total (N+1) F u r s - shifted N F u r s| ≤ 2*((s:ℝ)/(N+1)) := by
  rw [total_arrays,shift_arrays,← integral_sub
    (poisson_integrable_linear _ (rootCount_bound _ _ _ _))
    (poisson_integrable_linear _ (shiftCount_bound _ _ _ _))]
  have hh (l : ℕ) :
      |rootCount (N+1) F u r l - shiftCount N F u r l| ≤ 0 + (2/((N:ℝ)+1))*l :=
    (count_move F u r l).trans_eq (by ring)
  exact (poisson_abs_mean_le _ hh).trans_eq (by ring)

def drift (N : ℕ) :=
  scoreScale (N+1) - scoreScale N + 2*(scoreScale N/(N+1))

lemma drift_bound (F : Table κ p) (u : Kind L → ℝ) (r : ℝ≥0) :
    |total (N+1) F u r (scoreRate (N+1)) - shifted N F u r (scoreRate N)| ≤ drift N := by
  have hh : scoreRate N ≤ scoreRate (N+1) := scoreScale_mono (Nat.le_succ N)
  exact (abs_sub_le _ _ _).trans (add_le_add (total_rate _ _ _ _ _ _ hh) (total_move F u r _))

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
