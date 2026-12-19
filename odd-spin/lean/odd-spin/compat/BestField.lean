-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ReadBounds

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

variable {p L N : ℕ} {F : Table κ p} {d : ℝ≥0}

lemma optimal (d : ℝ≥0) (F : Table κ p) (L N : ℕ) :
    ∃ u, Maximizes (graphFamily d F) L N u := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  exact exists_maximum _ _ _ (make_controlled L N hb hf _ d le_rfl)

def best (d : ℝ≥0) (F : Table κ p) (L N : ℕ) := (optimal d F L N).choose

lemma best_spec (d : ℝ≥0) (F : Table κ p) (L N : ℕ) :
    Maximizes (graphFamily d F) L N (best d F L N) := (optimal d F L N).choose_spec

lemma fee_scaling (L N : ℕ) (u : Kind L → ℝ) :
    penalty L N u = scoreScale N * penalty L 1 u := by
  rw [penalty,penalty,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  unfold feeTerm fee
  simp only [show scoreScale 1 = 1 by simp [scoreScale]]
  ring

lemma fee_difference (N : ℕ) {u : Kind L → ℝ} (hu : u ∈ Box L) :
    penalty L (N+1) u - penalty L N u ≤ scoreScale (N+1) - scoreScale N := by
  rw [fee_scaling L (N+1),fee_scaling L N,← sub_mul]
  have hh := (penalty_bound L 1 hu).2
  rw [show scoreScale 1 = 1 by simp [scoreScale]] at hh
  exact mul_le_of_le_one_right (sub_nonneg.mpr (scoreScale_mono (Nat.le_succ N))) hh

def potential (d : ℝ≥0) (F : Table κ p) (L N : ℕ) :=
  pressure (graphFamily d F) L N (best d F L N) - penalty L N (best d F L N)

lemma step_upper (d : ℝ≥0) (F : Table κ p) (L N : ℕ) :
    let u := best d F L N
    pressure (graphFamily d F) L (N+1) u - pressure (graphFamily d F) L N u ≤
      potential d F L (N+1) - potential d F L N + (scoreScale (N+1) - scoreScale N) := by
  have hh := (best_spec d F L (N+1)).2 (best_spec d F L N).1
  change pressure (graphFamily d F) L (N+1) (best d F L N) - penalty L (N+1) (best d F L N) ≤
    potential d F L (N+1) at hh
  have hi := fee_difference N (best_spec d F L N).1
  dsimp only [potential] at hh ⊢
  linarith

lemma potential_error (d : ℝ≥0) (F : Table κ p) (L N : ℕ) :
    |potential d F L N - poissonGraph d F N| ≤ 2*scoreScale N := by
  have hh := penalty_bound L N (best_spec d F L N).1
  have hi := abs_le.mp (pressure_graph d F N (best d F L N))
  rw [potential,abs_le]
  constructor <;> linarith

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
