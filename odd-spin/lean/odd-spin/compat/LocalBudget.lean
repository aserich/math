-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PressureMove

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

variable {p k L N : ℕ} [NeZero N] {B : ℝ} {F : Table κ p}
    {I : ℕ → Type} [∀ k,Fintype (I k)] [∀ k,DecidableEq (I k)]
    {Q : Tests κ I L}

def Limited (Q : Tests κ I L) (B : ℝ) :=
  ∀ k e c, FitsCost (Q k e c) (B+B*k)

omit [NeZero N] in
lemma combined_bound {J : Type} {W : Question L J} (D : Decor L N) (E : Energy N)
    (i : J → Fin N) (h : FitsCost W B) : |D.combined E W i - D.free E| ≤ B := by
  rw [Decor.free,← backwardLog_prod_fst _ _ W.U,Decor.combined]
  apply backwardLog_stability _ _ _ (gridExponents_pos L)
  intro w
  rw [add_sub_cancel_left]
  exact h _ _

lemma local_bound (D : Decor L N) (E : Energy N) (h : Limited Q B) (k : ℕ) :
    |localValue D E Q k - D.free E| ≤ B+B*k := by
  rw [localValue,← (FiniteLaw.uniform : FiniteLaw κ).expect_const (D.free E),
    ← FiniteLaw.expect_sub]
  apply FiniteLaw.abs_expect_le; intro c
  rw [← (turns (κ := κ) k).expect_const (D.free E),← FiniteLaw.expect_sub]
  apply FiniteLaw.abs_expect_le; intro e
  rw [← (FiniteLaw.uniform : FiniteLaw (I k → Fin N)).expect_const (D.free E),
    ← FiniteLaw.expect_sub]
  exact FiniteLaw.abs_expect_le _ fun i => combined_bound D E i (h _ _ _)

lemma local_formula (D : Decor L N) (E : Energy N) (h : Limited Q B) (s : ℝ≥0) :
    localGain D E s Q = ∫ k, localValue D E Q k - D.free E ∂poissonMeasure s := by
  have hh : Integrable (localValue D E Q) (poissonMeasure s) := by
    have hg := (poisson_integrable_linear s (local_bound D E h)).add (integrable_const (D.free E))
    simpa only [Pi.add_def,sub_add_cancel] using hg
  rw [localGain,integral_sub hh (integrable_const _),integral_const,probReal_univ,one_smul]

lemma gain_bound (D : Decor L N) (E : Energy N) (h : Limited Q B) (s : ℝ≥0) :
    |localGain D E s Q| ≤ B+B*s := by
  rw [local_formula D E h s]
  exact poisson_abs_mean_le _ (local_bound D E h)

lemma gain_int (u : Kind L → ℝ) (F : Table κ p) (h : Limited Q B) (r s t : ℝ≥0) :
    Integrable (fun z => averageGain (decorate u z) F r s Q) (points L N t) := by
  apply Integrable.of_bound (points_meas _).aestronglyMeasurable (B+B*s)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  exact abs_integral_le_bound_ae _ (ae_of_all _ fun E => gain_bound _ E h _)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
