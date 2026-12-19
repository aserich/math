module

public import OddSpin.HjMGF

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

theorem cubics {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    15*z^3 ≤ m3 z ∧ m3 z ≤ 120*z^3 := by
  have up (n : ℕ) (hn : 3 ≤ n) : z^n ≤ z^3 :=
    pow_le_pow_of_le_one hz hu hn
  unfold m3
  constructor
  · linarith [show 0 ≤ z^4 by positivity, show 0 ≤ z^5 by positivity,
              show 0 ≤ z^6 by positivity, show 0 ≤ z^7 by positivity,
              show 0 ≤ z^8 by positivity, show 0 ≤ z^9 by positivity]
  · linarith [up 4 (by decide),up 5 (by decide),up 6 (by decide),
              up 7 (by decide),up 8 (by decide),up 9 (by decide),show 0 ≤ z^3 by positivity]

set_option maxHeartbeats 800000 in
theorem fourth_upper {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    m4 z ≤ 10000*z^4 := by
  have up (n : ℕ) (hn : 4 ≤ n) : z^n ≤ z^4 :=
    pow_le_pow_of_le_one hz hu hn
  unfold m4
  linarith [up 5 (by decide),up 6 (by decide),up 7 (by decide),up 8 (by decide),
    up 9 (by decide),up 10 (by decide),up 11 (by decide),up 12 (by decide),
    up 13 (by decide),up 14 (by decide),up 15 (by decide),up 16 (by decide),
    show 0 ≤ z^4 by positivity]

theorem g_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10000) : g a ≤ a^2 := by
  have h := y_bounds ha (by linarith)
  change a ≤ y a ∧ y a ≤ 2*a at h
  have hw : 1+y a = exp a := by unfold y;ring
  have hp := ha.trans h.1
  have hu : y a ≤ 1 := by linarith
  have ht := log_three hp
  have hb := log_two hp
  rw [hw,log_exp] at ht hb
  have hq : (y a)^4 ≤ (y a)^3/5000 := by
    linarith [mul_le_mul_of_nonneg_right (show y a ≤ 1/5000 by linarith)
      (show 0 ≤ y a ^ 3 by positivity)]
  have he : (y a)^2 - (y a)^3 ≤ a^2 := by
    have hc : 0 ≤ y a - y a ^ 2 / 2 := by nlinarith
    nlinarith [sq_le_sq₀ hc ha |>.mpr hb,show 0 ≤ y a ^ 4 by positivity]
  have hl := (Mean.sandwich ha).1
  unfold m2 at hl
  linarith [(cubics hp hu).1,fourth_upper hp hu, show 0 ≤ y a ^ 3 by positivity]

theorem g_ge {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    a^2 - 320*a^3 ≤ g a := by
  have h := y_bounds ha ha'
  change a ≤ y a ∧ y a ≤ 2*a at h
  have hp := ha.trans h.1
  have hu : y a ≤ 1 := by linarith
  have hw : 1+y a = exp a := by unfold y;ring
  have hb := log_two hp
  rw [hw,log_exp] at hb
  have hl := (Mean.sandwich ha).2
  unfold m2 at hl
  linarith [(cubics hp hu).2, pow_le_pow_left₀ ha h.1 2,
    pow_le_pow_left₀ hp h.2 3,show 0 ≤ y a ^ 3 by positivity,show 0 ≤ y a ^ 4 by positivity]

def oneMoment (a r : ℝ) (x : ℝ) : ℝ := exp (log (field a x)*r)

theorem one_int {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Integrable (oneMoment a r) normal := by
  apply (Mean.basic ha).integ.mono'
  · have hc : Continuous (field a) := by unfold field; fun_prop
    exact (((hc.log (fun x => (field_pos a x).ne')).mul continuous_const).rexp).aestronglyMeasurable
  · filter_upwards with x
    unfold oneMoment
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine (exp_frac_tangent hr hr').trans ?_
    rw [exp_log (field_pos a x)]
    nlinarith [field_ge a x]

theorem one_large {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ x, oneMoment a r x ∂normal) ≤ exp (a*r) := by
  have H := (((Mean.basic ha).over (exp a)).minus (Mean.const 1)).times r
  have H' := ((Mean.const 1).plus H).times (exp (a*r))
  have hi := one_int ha hr hr'
  have ht : Mean (oneMoment a r) (∫ x, oneMoment a r x ∂normal) := ⟨hi,rfl⟩
  have he : 1+y a = exp a := by unfold y;ring
  have hw := ht.le H' (by
    intro x
    have hh := exp_frac_tangent (z:=log (field a x)-a) hr hr'
    rw [exp_sub,exp_log (field_pos a x)] at hh
    unfold oneMoment
    convert mul_le_mul_of_nonneg_left hh (exp_pos (a*r)).le using 1
    rw [← exp_add]
    congr 1;ring)
  rw [he,div_self (exp_pos _).ne'] at hw
  linarith

theorem one_small {a r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ x, oneMoment a r x ∂normal) ≤ exp (r*(a-a^2+320*a^3+2*r*a)) := by
  have hi := one_int ha hr hr'
  have ht : Mean (oneMoment a r) (∫ x, oneMoment a r x ∂normal) := ⟨hi,rfl⟩
  have H := ((Mean.const 1).plus ((Mean.logfield ha).times r)).plus
    ((Mean.first ha).times (r^2))
  have hw := ht.le H (fun x => fractional (field_ge a x) hr hr')
  have hy : y a ≤ 2*a := (y_bounds ha ha').2
  linarith [mul_le_mul_of_nonneg_left (g_ge ha ha') hr,
    mul_le_mul_of_nonneg_left hy (sq_nonneg r),
    add_one_le_exp (r*(a-a^2+320*a^3+2*r*a))]

end
end OddSpin.HJ

