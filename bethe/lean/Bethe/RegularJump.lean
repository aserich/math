module
public import Bethe.RegularSelect

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


variable (hd : 2 < d) (hc : 1 < c)
include hd hc

theorem left_deriv :
    HasDerivWithinAt (value d c) (rate d c (critical d c) 0)
      (Set.Iic (critical d c)) (critical d c) := by
  have hk := critical_pos hd hc
  refine (rate_derive (by linarith : 0 < c) hk.le d 0).hasDerivWithinAt.congr_of_eventuallyEq
    ?_ (below_value_eq hd hc hk.le le_rfl)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hk)] with w hw hw'
  exact below_value_eq hd hc (le_of_lt hw') hw

theorem right_deriv :
    HasDerivWithinAt (value d c) (rate d c (critical d c) (2*shift d c))
      (Set.Ici (critical d c)) (critical d c) := by
  have hk := critical_pos hd hc
  have hd' : 1 < d := by linarith
  have hc' : 0 < c := by linarith
  have h0 := mul_pos (by norm_num : (0:ℝ) < 2) (shift_pos hd hc)
  let r := 2*shift d c
  have hr : Opt d c (critical d c) r := (critical_opt hd hc _).mpr (Or.inr rfl)
  rw [← hasDerivWithinAt_Ioi_iff_Ici,hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have h1 := (rate_derive hc' hk.le d r).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  have h2 := ((rate_cont hc' hk.le d).tendsto _).comp (jump_size hd hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hh : critical d c < w := hw
    rw [slope_def_field,slope_def_field,hr.value_eq]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (below_value hd' hc' (hk.trans hh).le h0.le) le_rfl) (sub_nonneg.mpr hh.le)
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hh : critical d c < w := hw
  have hp := choice_opt hd' hc' (hk.trans hh).le
  rw [slope_def_field,hp.value_eq,hr.value_eq,Function.comp_apply,div_le_iff₀ (sub_pos.mpr hh)]
  exact (sub_le_sub_left (hr.2 _ hp.1) _).trans (phi_tangent hd' hc' hk.le (hk.trans hh).le _)

/-- The two one-sided derivatives exist and differ strictly. -/
theorem first_order :
    derivWithin (value d c) (Set.Iic (critical d c)) (critical d c) <
    derivWithin (value d c) (Set.Ici (critical d c)) (critical d c) := by
  rw [(left_deriv hd hc).derivWithin (uniqueDiffWithinAt_Iic _),
    (right_deriv hd hc).derivWithin (uniqueDiffWithinAt_Ici _)]
  exact rate_mono (by linarith) hc (critical_pos hd hc).le le_rfl
    (mul_pos (by norm_num) (shift_pos hd hc))

theorem kink : ¬DifferentiableAt ℝ (value d c) (critical d c) := by
  intro hf
  have h := first_order hd hc
  rw [hf.derivWithin (uniqueDiffWithinAt_Iic _),hf.derivWithin (uniqueDiffWithinAt_Ici _)] at h
  exact lt_irrefl _ h

end
end Bethe.Regular
