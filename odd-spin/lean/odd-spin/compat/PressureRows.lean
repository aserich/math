-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ProbeLaw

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

variable {p l L N : ℕ} [NeZero N] {F : Table κ p} {B : ℝ}

/-- The entire extensive free energy with probe intensity s. -/
def total (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r s : ℝ≥0) :=
  load (fun D : Decor L N => averagedFree D F r) u s

def shifted (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r s : ℝ≥0) :=
  load (fun D : Decor L N => averagedFree D.lift F r) u s

lemma total_cost (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r s : ℝ≥0) :
    |total N F u r s - graphMean F r N| ≤ (s:ℝ) := by
  have hh (z : Points L N) :
      ‖averagedFree (decorate u z) F r - graphMean F r N‖ ≤ (z.1:ℝ) := by
    rw [Real.norm_eq_abs]
    exact graphMean_diff _ _ _ (row_le _ _ _)
  have he := norm_integral_le_of_norm_le (census L N s).1 (ae_of_all _ hh)
  rw [integral_sub (free_int F r s u) (integrable_const _),integral_const,probReal_univ,one_smul,
    Real.norm_eq_abs,(census L N s).2] at he
  exact he

lemma total_shift (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (N : ℕ) [NeZero N] (u : Kind L → ℝ) (d s : ℝ≥0) :
    |total N F u (d*N) s - total N F u (reservoirRate d p N) s| ≤ (d:ℝ)*p*B := by
  unfold total load
  rw [← integral_sub (free_int _ _ _ _) (free_int _ _ _ _)]
  exact abs_integral_le_bound_ae _ (ae_of_all _ fun z =>
    pressure_shift hb hf d (decorate u z).free_lipschitz)

def rootCount (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r : ℝ≥0) (l : ℕ) :=
  ∫ w, averagedFree (located u (rootArray l w)) F r
    ∂rootLaw l (fun _ => (weights L).prod (finiteUniform (Fin N)))

def shiftCount (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r : ℝ≥0) (l : ℕ) :=
  ∫ w, averagedFree (located u (rootArray l w)).lift F r
    ∂rootLaw l (fun _ => (weights L).prod (finiteUniform (Fin N)))

lemma total_arrays (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r s : ℝ≥0) :
    total N F u r s = ∫ l, rootCount N F u r l ∂poissonMeasure s :=
  integral_familyLaw _ _ (fun l w => averagedFree (located u (rootArray l w)) F r)
    (fun _ => measurable_of_countable _) (free_int F r s u)

lemma shift_arrays (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r s : ℝ≥0) :
    shifted N F u r s = ∫ l, shiftCount N F u r l ∂poissonMeasure s :=
  integral_familyLaw _ _ (fun l w => averagedFree (located u (rootArray l w)).lift F r)
    (fun _ => measurable_of_countable _) (lift_int F r s u)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
