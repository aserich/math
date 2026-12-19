-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import OutsideLog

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

variable {J : Type} [Fintype J] [DecidableEq J] {L N : ℕ}

def controlError (L a : ℕ) (B : ℝ) (K : ℕ) (V : PrescribedTree (L+1) → ℝ) :=
  2*powerTail B K +
    ∑ k ∈ Finset.range K, |insertionRadius B|^(k+1)/(k+1)*((a:ℝ)*polar L V k)

lemma variation_nonneg (R : Population L N) (S : PrescribedTree (L+1)) :
    0 ≤ variation R S := by
  apply Finset.sum_nonneg
  intro A _
  unfold mad sumOver
  exact R.P.expect_nonneg fun _ => FiniteLaw.expect_nonneg _ fun _ => abs_nonneg _

lemma polar_nonneg {V : PrescribedTree (L+1) → ℝ} (h : ∀ S, 0 ≤ V S) (k : ℕ) :
    0 ≤ polar L V k :=
  qExpect_nonneg _ (grid_strictMono (by omega)).monotone grid_nonneg _ h _ _

/-- Uniform in the external finite hierarchy and all its exponents on the grid.
The old input labels are sampled independently with replacement. -/
theorem finite_comparison (R : Population L N) {Q : Question L J} {B : ℝ}
    (hb : 0 ≤ B) (h : FitsCost Q B) (K : ℕ)
    {a : ℕ} (ha : Fintype.card J ≤ a) :
    |ask R Q - predict R Q| ≤ controlError L a B K (variation R) := by
  let m := grid (L+1) 0 (L+1)
  have he (k : ℕ) :
      |polar L (actualCoeff R Q B) k - polar L (modelCoeff R Q B) k| ≤
        (a:ℝ)*polar L (variation R) k := by
    have hh := qExpect_difference_bound m (grid_strictMono (by omega)).monotone grid_nonneg
      _ _ _ (coeff_close R hb h) k (single _)
    have h' : (Fintype.card J:ℝ) * polar L (variation R) k ≤ (a:ℝ) * polar L (variation R) k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (polar_nonneg (variation_nonneg R) _)
    exact le_trans (by simpa only [polar,m,mul_comm (Fintype.card J:ℝ),qExpect_mul_const] using hh) h'
  have hu := logExpansion_comparison K (expanded_actual R hb h K) (expanded_model R hb h K)
  rw [sub_sub_sub_cancel_right] at hu
  refine hu.trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
  intro i _
  exact mul_le_mul_of_nonneg_left (he i) (by positivity)

def Accurate (R : Population L N) (a : ℕ) (B ε : ℝ) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (_ : Fintype.card I ≤ a)
    (Q : Question L I), FitsCost Q B → |ask R Q - predict R Q| ≤ ε

#print axioms finite_comparison

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
