-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import RowEnergy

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

open SizeCoupling

variable {p l L N : ℕ}

lemma reroute (u : Kind L → ℝ) (a : Fin l → Kind L)
    (z : Fin l → Fin (N+1) × Fin N) (E : Energy (N+1)) :
    |(row u a (fun i => newIndex (z i))).free E -
      (row u a (fun i => oldIndex (z i))).lift.free E| ≤
      2 * ∑ d, if (z d).1 = 0 then (1:ℝ) else 0 := by
  rw [lift_row]
  refine backwardLog_stability _ _ _ (gridExponents_pos L) ?_
  intro w
  dsimp only [Decor.score,row,Decor.state]
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  by_cases hd : (z d).1 = 0
  · rw [ite_eq_left hd,mul_one]
    exact (abs_sub _ _).trans ((add_le_add (log_le _ _ _ _) (log_le _ _ _ _)).trans (by norm_num))
  · rw [same_index_off_new (z d) hd,ite_eq_right hd,sub_self,abs_zero,mul_zero]

lemma mean_reroute [NeZero N] (u : Kind L → ℝ) (a : Fin l → Kind L)
    (F : Table κ p) (r : ℝ≥0) :
    |FiniteLaw.uniform.expect (fun t : Fin l → Fin (N+1) => averagedFree (row u a t) F r) -
      FiniteLaw.uniform.expect (fun t : Fin l → Fin N => averagedFree (row u a t).lift F r)| ≤
        2*((l:ℝ)/(N+1)) := by
  let R := FiniteLaw.pi (fun _ : Fin l => indexLaw N)
  have hn := FiniteLaw.Projects.pi (fun _ : Fin l => newIndex_projects N)
  have ho := FiniteLaw.Projects.pi (fun _ : Fin l => oldIndex_projects N)
  simp only [FiniteLaw.pi_uniform] at hn ho
  rw [← hn (fun t => averagedFree (row u a t) F r),
    ← ho (fun t => averagedFree (row u a t).lift F r),
    ← FiniteLaw.expect_sub,← expected_new_count,← FiniteLaw.expect_mul_left]
  refine (R.abs_expect_le_expect_abs _).trans (R.expect_mono ?_)
  exact fun z => averaged_diff _ _ _ _ (reroute u a z)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
