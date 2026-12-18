module
public import Bethe.RegularDerivative

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


variable {m : ℝ}

theorem slope_between (hab : a < b) (he : defect d c w a = defect d c w b) :
    ∃ t ∈ Set.Ioo a b, slope d c w t = 0 := by
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_zero (f':=fun v => exp v * slope d c w v)
    hab (defect_continuous d c w).continuousOn he (fun v _ => defect_deriv d c w v)
  exact ⟨t,ht,(mul_eq_zero.mp hh).resolve_left (exp_pos t).ne'⟩

theorem turning (hd : 1 < d) (hab : a < b) (he : slope d c w a = slope d c w b) :
    ∃ m ∈ Set.Ioo a b, curvature d w m = 0 := by
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_zero
    (f':=fun v => (d-1)*exp ((d-2)*v)*curvature d w v)
    hab (slope_continuous d c w).continuousOn he (fun v _ => slope_deriv d c w v)
  exact ⟨t,ht,(mul_eq_zero.mp hh).resolve_left (mul_pos (sub_pos.mpr hd) (exp_pos _)).ne'⟩

theorem curvature_decr (hd : 1 < d) (w : ℝ) : StrictAnti (curvature d w) := by
  intro x y he
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (exp_lt_exp.mpr he) (by linarith)) _

theorem left_shape (hd : 1 < d) (hm : curvature d w m = 0) (c : ℝ) :
    StrictMonoOn (slope d c w) (Set.Iic m) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (slope_continuous _ _ _).continuousOn
  intro v hv
  rw [interior_Iic] at hv
  rw [(slope_deriv d c w v).deriv]
  exact mul_pos (mul_pos (sub_pos.mpr hd) (exp_pos _)) (hm.symm.trans_lt (curvature_decr hd w hv))

theorem right_shape (hd : 1 < d) (hm : curvature d w m = 0) (c : ℝ) :
    StrictAntiOn (slope d c w) (Set.Ici m) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (slope_continuous _ _ _).continuousOn
  intro v hv
  rw [interior_Ici] at hv
  rw [(slope_deriv d c w v).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hd) (exp_pos _))
    ((curvature_decr hd w hv).trans_eq hm)

theorem slope_signs (hd : 1 < d) (hab : a < b)
    (ha : slope d c w a = 0) (hb : slope d c w b = 0) :
    (∀ v, v < a → slope d c w v < 0) ∧
    (∀ v, a < v → v < b → 0 < slope d c w v) ∧
    (∀ v, b < v → slope d c w v < 0) := by
  obtain ⟨m,⟨ham,hmb⟩,hm⟩ := turning hd hab (ha.trans hb.symm)
  have hl := left_shape hd hm c
  have hr := right_shape hd hm c
  refine ⟨fun v hv => (hl (hv.trans ham).le ham.le hv).trans_eq ha,?_,
    fun v hv => (hr hmb.le (hmb.trans hv).le hv).trans_eq hb⟩
  intro v hv hv'
  rcases le_total v m with h|h
  · exact ha.symm.trans_lt (hl ham.le h hv)
  exact hb.symm.trans_lt (hr h hmb.le hv')

theorem defect_drop (hab : a < b) (h : ∀ t, a < t → t < b → slope d c w t < 0) :
    defect d c w b < defect d c w a := by
  have hh := strictAntiOn_of_deriv_neg (convex_Icc a b)
    (defect_continuous d c w).continuousOn (by
      intro x hx
      rw [interior_Icc] at hx
      rw [(defect_deriv d c w x).deriv]
      exact mul_neg_of_pos_of_neg (exp_pos _) (h x hx.1 hx.2))
  exact hh (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab

theorem defect_rise (hab : a < b) (h : ∀ t, a < t → t < b → 0 < slope d c w t) :
    defect d c w a < defect d c w b := by
  have hh := strictMonoOn_of_deriv_pos (convex_Icc a b)
    (defect_continuous d c w).continuousOn (by
      intro x hx
      rw [interior_Icc] at hx
      rw [(defect_deriv d c w x).deriv]
      exact mul_pos (exp_pos _) (h x hx.1 hx.2))
  exact hh (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab

end
end Bethe.Regular
