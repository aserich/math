module
public import Occupy.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

theorem mid_pos (hr : 0 < r) (hs : 0 < s) : 0 < mid r s := by unfold mid; positivity

theorem mid_rule (hr : 0 < r) (hs : 0 < s) : ((r:ℝ)+s)*mid r s = r*s :=
  mul_div_cancel₀ _ (by positivity)

theorem mid_sq (hr : 0 < r) (hs : 0 < s) :
    (r-mid r s)*(s-mid r s) = (mid r s)^2 := by
  linear_combination -(mid_rule hr hs)

theorem mid_left (hr : 0 < r) (hs : 0 < s) : mid r s < r := by
  have h := cut_left (show 0<(r:ℝ) by positivity) (show 0<(s:ℝ) by positivity) le_rfl
  rw [cut_zero (by positivity) (by positivity)] at h
  exact h

theorem mid_right (hr : 0 < r) (hs : 0 < s) : mid r s < s := by
  have h := cut_right (show 0<(r:ℝ) by positivity) (show 0<(s:ℝ) by positivity) le_rfl
  rw [cut_zero (by positivity) (by positivity)] at h
  exact h

def gradient (r s : ℕ) (x : ℝ) := 2*log x - log (r-x) - log (s-x)

theorem gradient_mid (hr : 0 < r) (hs : 0 < s) : gradient r s (mid r s) = 0 := by
  have h := congrArg log (mid_sq hr hs)
  rw [log_mul (sub_pos.mpr (mid_left hr hs)).ne' (sub_pos.mpr (mid_right hr hs)).ne',
    log_pow] at h
  push_cast at h
  unfold gradient
  linarith

theorem loss_mid (hr : 0 < r) (hs : 0 < s) : loss r s (mid r s) = 0 := by
  have h := center (show 0 < (r:ℝ) by positivity) (show 0 < (s:ℝ) by positivity)
  rw [cut_zero (by positivity) (by positivity)] at h
  have t : time r s (mid r s) = 0 := by
    have hg := gradient_mid hr hs
    unfold gradient at hg
    unfold time
    linarith
  rw [loss,← duality,t,mul_zero,zero_mul,add_zero,mid,h,sub_self]

theorem loss_cont (r s : ℕ) : Continuous (loss r s) := by
  have h (a : ℝ) : Continuous fun x => total x (a-x) := by
    have g : Continuous fun x => a-x := continuous_const.sub continuous_id
    exact ((Real.continuous_mul_log.comp (continuous_id.add g)).sub Real.continuous_mul_log).sub
      (Real.continuous_mul_log.comp g)
  exact continuous_const.sub ((h r).add (h s))

theorem component_diff (hx : 0 < x) (hu : x < u) :
    HasDerivAt (fun t => total t (u-t)) (log (u-x) - log x) x := by
  have hp := sub_pos.mpr hu
  have f := hasDerivAt_id' x
  have g := f.const_sub u
  have h := (((f.fun_mul (f.log hx.ne')).const_sub (u*log u)).fun_sub
    (g.fun_mul (g.log hp.ne')))
  simp only [total,add_sub_cancel]
  convert h using 1
  field_simp
  ring

theorem loss_diff (hx : 0 < x) (hr : x < r) (hs : x < s) :
    HasDerivAt (loss r s) (gradient r s x) x := by
  have h := ((component_diff hx hr).fun_add (component_diff hx hs)).const_sub (total r s)
  convert h using 1
  · rfl
  unfold gradient
  ring

theorem gradient_diff (hr : 0 < r) (hs : 0 < s) :
    HasDerivAt (gradient r s) (((r:ℝ)+s)/(mid r s)^2) (mid r s) := by
  have hm := mid_pos hr hs
  have hp := sub_pos.mpr (mid_left hr hs)
  have hq := sub_pos.mpr (mid_right hr hs)
  have f := hasDerivAt_id' (mid r s)
  have h := (((f.log hm.ne').const_mul 2).fun_sub ((f.const_sub (r:ℝ)).log hp.ne')).fun_sub
    ((f.const_sub (s:ℝ)).log hq.ne')
  convert h using 1
  · rfl
  apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
  rw [mul_div_cancel₀ _ (sq_pos_of_pos hm).ne']
  have hu : (mid r s)^2 / (r-mid r s) = s-mid r s := by
    rw [← mid_sq hr hs,mul_div_cancel_left₀ _ hp.ne']
  have hv : (mid r s)^2 / (s-mid r s) = r-mid r s := by
    rw [← mid_sq hr hs,mul_div_cancel_right₀ _ hq.ne']
  have hw : (mid r s)^2/mid r s = mid r s := by
    rw [sq,mul_div_cancel_right₀ _ hm.ne']
  linear_combination -2 * hw - hu - hv
end
end Occupy
