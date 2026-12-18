module
public import Bethe.Derivative

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable {c w x y W t s L : ℝ}


/-- Uniform quantitative modulus for the logarithmic contraction. -/
def speed (c W : ℝ) := (if c < 1 then 1-c else 1) / (32*(2+W)^2)
def rate (c W t : ℝ) := speed c W * (if c < 1 then t else t^2)

theorem speed_pos (c : ℝ) (hW : 0 ≤ W) : 0 < speed c W := by
  apply div_pos _ (by positivity)
  split
  · exact sub_pos.mpr ‹_›
  exact one_pos

theorem rate_pos (c : ℝ) (hW : 0 ≤ W) (ht : 0 < t) : 0 < rate c W t :=
  mul_pos (speed_pos c hW) (by split <;> positivity)

theorem exp_gap (ht : 0 < t) (ht' : t ≤ 1) (hx : t/2 ≤ x) :
    t/4 ≤ 1 - exp (-x) := by
  have ha : t/2 + 1 ≤ exp x := (add_le_add_left hx _).trans (add_one_le_exp x)
  rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-t/4 by linarith),
    mul_le_mul_of_nonneg_left ht' ht.le,ht]

theorem gDen_upper (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W) (hx : 0 ≤ x) :
    gDen c w x ≤ (2+W)^2 * exp x := by
  apply le_of_mul_le_mul_right _ (exp_pos x)
  rw [gDen_mul,show (2+W)^2*exp x*exp x = ((2+W)*exp x)*((2+W)*exp x) by ring]
  have he := one_le_exp_iff.mpr hx
  have hW := hw.trans hw'
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · nlinarith only [hc1,he,mul_le_mul_of_nonneg_right hw' (exp_pos x).le]
  nlinarith only [hc1,he,mul_le_mul_of_nonneg_left he hw,hw',mul_le_mul_of_nonneg_right hw' (exp_pos x).le]

theorem gDen_gap (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : t ≤ x) :
    2 * rate c W t * gDen c w x ≤ gDen c w x - gDen c w (x/2) := by
  have hp := ht.trans_le hx
  have hW := hw.trans hw'
  have hd := rate_pos c hW ht
  have ha : t/4 * exp x ≤ exp x - exp (x/2) := by
    have hh := mul_le_mul_of_nonneg_right (exp_gap ht ht' (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ)≤2))) (exp_pos x).le
    rwa [sub_mul,one_mul,← exp_add,show -(x/2)+x=x/2 by ring] at hh
  have hb := gDen_aux hc hc1 hw hp.le (half_pos hp).le
  have hg := gDen_upper hc hc1 hw hw' hp.le
  refine (mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num : (0:ℝ)≤2) hd.le)).trans ?_
  rw [gDen_sub,rate,speed]
  by_cases h : c < 1
  · simp only [ite_eq_left h]
    have hu : (1-c)/4 ≤ 1-c*exp (-x) := by
      linarith only [h,mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))]
    refine le_trans (le_of_eq ?_) (mul_le_mul ha (hu.trans hb)
      (by linarith) (sub_nonneg.mpr (exp_le_exp.mpr (half_le_self hp.le))))
    field_simp
    ring
  simp only [ite_eq_right h]
  have hu : t/4 ≤ 1-c*exp (-x) := (exp_gap ht ht' ((half_le_self ht.le).trans hx)).trans
    (sub_le_sub_left (mul_le_of_le_one_left (exp_pos _).le hc1) _)
  refine le_trans (le_of_eq ?_) (mul_le_mul ha (hu.trans hb)
    (by positivity) (sub_nonneg.mpr (exp_le_exp.mpr (half_le_self hp.le))))
  field_simp
  ring

theorem dg_gap (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : t ≤ x) :
    2 * rate c W t * dg c w (x/2) ≤ dg c w (x/2) - dg c w x := by
  have hh := gDen_gap hc hc1 hw hw' ht ht' hx
  have hu := div_le_div_of_nonneg_right hh (gDen_pos hc hw x).le
  rw [sub_div,div_self (gDen_pos hc hw x).ne',mul_div_cancel_right₀ _ (gDen_pos hc hw x).ne'] at hu
  have hq := mul_le_mul_of_nonneg_right hu (dg_nn hc hw (x/2))
  rw [sub_mul,one_mul,show gDen c w (x/2)/gDen c w x * dg c w (x/2) = dg c w x by
    unfold dg;field_simp [(gDen_pos hc hw x).ne',(gDen_pos hc hw (x/2)).ne']] at hq
  exact hq

theorem g_elastic (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : t ≤ x) :
    dg c w x * x ≤ exp (-(rate c W t)) * g c w x := by
  have hp := ht.trans_le hx
  have ha := dg_anti hc hc1 hw (half_pos hp).le (half_le_self hp.le)
  have hb := dg_gap hc hc1 hw hw' ht ht' hx
  have hd := rate_pos c (hw.trans hw') ht
  have hh : 2*dg c w x ≤ exp (-(rate c W t))*(dg c w x + dg c w (x/2)) := by
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-(rate c W t)))
      (add_nonneg (dg_nn hc hw x) (dg_nn hc hw (x/2))),hb,mul_le_mul_of_nonneg_left ha hd.le]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_left
    (g_half hc hc1 hw hp) (exp_pos (-(rate c W t))).le]

end
end Bethe
