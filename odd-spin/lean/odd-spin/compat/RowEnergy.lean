-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LocatedRow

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

variable {p l L N : ℕ} [NeZero N]

def graphMean (F : Table κ p) (r : ℝ≥0) (N : ℕ) [NeZero N] :=
  ∫ E, bareLog E ∂distribution N F r

lemma averaged_diff (D D' : Decor L N) (F : Table κ p) (r : ℝ≥0)
    {B : ℝ} (h : ∀ E, |D.free E - D'.free E| ≤ B) :
    |averagedFree D F r - averagedFree D' F r| ≤ B := by
  unfold averagedFree
  rw [← integral_sub (integrable_lipschitz_of_id _ (dist_first _ _ _) D.free_lipschitz)
    (integrable_lipschitz_of_id _ (dist_first _ _ _) D'.free_lipschitz)]
  exact abs_integral_le_bound_ae _ (ae_of_all _ h)

lemma graphMean_diff (D : Decor L N) (F : Table κ p) (r : ℝ≥0)
    {B : ℝ} (h : ∀ y σ, |D.H y σ| ≤ B) :
    |averagedFree D F r - graphMean F r N| ≤ B := by
  unfold averagedFree graphMean
  rw [← integral_sub (integrable_lipschitz_of_id _ (dist_first _ _ _) D.free_lipschitz)
    (integrable_lipschitz_of_id _ (dist_first _ _ _) (bare_lip _))]
  exact abs_integral_le_bound_ae _ (ae_of_all _ fun E => bare_control D E h)

lemma average_row (u : Kind L → ℝ) (a : Fin l → Kind L) (t : Fin l → Fin N)
    (F : Table κ p) (r : ℝ≥0) :
    |averagedFree (row u a t) F r| ≤ |graphMean F r N| + l := by
  have hh := (abs_sub_abs_le_abs_sub _ _).trans (graphMean_diff (row u a t) F r (row_le u a t))
  linarith

lemma row_step (u : Kind L → ℝ) (w : Fin l → Place L N) (i : Place L N)
    (F : Table κ p) (r : ℝ≥0) :
    |averagedFree (located u (Fin.cons i w)) F r - averagedFree (located u w) F r| ≤ 1 :=
  averaged_diff _ _ _ _ (row_cons u w i)

lemma graphMean_eq (F : Table κ p) (d : ℝ≥0) (N : ℕ) :
    graphMean F (d*N) (max N 1) = poissonGraph d F N := by
  rw [graphMean,distribution,clauseLaw,finite_poisson _ _ _ _ (bare_lip _)]
  unfold poissonGraph Counts.randomLength
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [Counts.sampling_pi]
  apply FiniteLaw.expect_congr
  intro z
  simp only [Counts.pressureList,bareLog,FiniteLaw.logMean,FiniteLaw.expMoment,one_mul,
    div_one,List.map_ofFn,List.sum_ofFn,Finset.sum_apply]
  rfl

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
