-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PhysicalIntegral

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

lemma unmax [NeZero N] (f : ∀ n : ℕ, [NeZero n] → ℝ) :
    f (max N 1) = f N := by
  have hh : max N 1 = N := max_eq_left (Nat.succ_le_of_lt (NeZero.pos N))
  exact dependent_congr f hh
where
  dependent_congr (g : ∀ n : ℕ, [NeZero n] → ℝ) {i j : ℕ}
      [NeZero i] [NeZero j] (h : i = j) : g i = g j := by cases h; rfl

lemma pressure_total (F : Table κ p) (r : ℕ → ℝ≥0) (N : ℕ) (u : Kind L → ℝ) :
    pressure (make F r) L N u = total (max N 1) F u (r N) (scoreRate N) := by
  unfold pressure
  simp_rw [sample_eq]
  refine physical_integral F r (fun z => (decorate u z).free)
    (fun z => (decorate u z).free_lipschitz.continuous.measurable) (B := 0) ?_
  intro z E
  have hh := (abs_sub_abs_le_abs_sub _ _).trans (bare_control (decorate u z) E (row_le _ _ _))
  linarith

def graphFamily (d : ℝ≥0) (F : Table κ p) := make F (fun n => d*n)
def reservoir (d : ℝ≥0) (F : Table κ p) := make F (reservoirRate d p)

lemma total_eq (d : ℝ≥0) (F : Table κ p) (N : ℕ) [NeZero N] (u : Kind L → ℝ) :
    pressure (graphFamily d F) L N u = total N F u (d*N) (scoreRate N) := by
  rw [graphFamily,pressure_total]
  exact unmax (fun n => total n F u (d*N) (scoreRate N))

lemma pressure_graph (d : ℝ≥0) (F : Table κ p) (N : ℕ) (u : Kind L → ℝ) :
    |pressure (graphFamily d F) L N u - poissonGraph d F N| ≤ scoreScale N := by
  rw [graphFamily,pressure_total,← graphMean_eq]
  exact total_cost _ _ _ _ _

lemma reservoir_cost (d : ℝ≥0) {F : Table κ p} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (N : ℕ) [NeZero N] (u : Kind L → ℝ) :
    |pressure (graphFamily d F) L N u - pressure (reservoir d F) L N u| ≤ (d:ℝ)*p*B := by
  rw [total_eq,reservoir,pressure_total,
    unmax (N := N) (fun n => total n F u (reservoirRate d p N) (scoreRate N))]
  exact total_shift hb hf _ _ _ _

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
