module
public import Occupy.Localization

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

/-- The probability tilt uses the parameter c = -1/2, so the raw
    generating function is evaluated at exp u. -/
def mg (r s : ℕ) := mass r s (-(1:ℝ)/2)

def mgLog (r s : ℕ) (u : ℝ) :=
  log (mg r s u) - log ((r+s).choose r) - u * mid r s

theorem mg_pos (r s : ℕ) (u : ℝ) : 0 < mg r s u := mass_pos _ _ _ _
theorem mg_zero (r s : ℕ) : mg r s 0 = ((r+s).choose r:ℝ) := mass_zero _ _ _

theorem mean_mid (hr : 0 < r) (hs : 0 < s) : mean r s c 0 = mid r s := by
  have he := variance_rule r s c 0
  simp only [weight,mul_zero,exp_zero,sub_self,zero_mul,one_mul] at he
  apply mul_left_cancel₀ (show (r:ℝ)+s ≠ 0 by positivity)
  rw [mid_rule hr hs]
  linarith

theorem smooth_var (r s : ℕ) (c u : ℝ) :
    DifferentiableAt ℝ (variance r s c) u := by
  have hd : DifferentiableAt ℝ (second r s c) u := by
    unfold second term
    fun_prop
  exact (hd.div (mass_diff r s c u).differentiableAt (mass_pos r s c u).ne').sub
    ((mean_diff r s c u).differentiableAt.pow 2)

theorem var_mid (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) :
    variance r s (-(1:ℝ)/2) 0 = (mid r s)^2 / ((r:ℝ)+s-1) := by
  let c : ℝ := -1/2
  have dm : HasDerivAt (mean r s c) (variance r s c 0) 0 := by
    convert mean_diff r s c 0 using 1
    unfold c
    ring
  have dw : HasDerivAt (weight c) 1 0 := by
    convert Real.hasDerivAt_exp 0 using 1
    · funext t
      unfold weight c
      congr 1
      ring
    · simp
  have dv := (smooth_var r s c 0).hasDerivAt
  have a := (dw.const_sub 1).fun_mul dv
  have b := ((dw.fun_mul (dm.const_sub (r:ℝ))).fun_mul (dm.const_sub (s:ℝ))).fun_sub
    (dm.pow 2)
  have eq := a.unique (b.congr_of_eventuallyEq
    (Eventually.of_forall (fun t => variance_rule r s c t)))
  rw [mean_mid hr hs,show weight c 0=1 by simp [weight]] at eq
  have h : (3:ℝ) ≤ r+s := by exact_mod_cast hk
  rw [eq_div_iff (by linarith)]
  change variance r s c 0 * _ = _
  push_cast at eq
  linarith only [eq,mid_sq hr hs]

theorem mgLog_diff (r s : ℕ) (t : ℝ) :
    HasDerivAt (mgLog r s) (mean r s (-(1:ℝ)/2) t - mid r s) t := by
  have h := (mass_diff r s (-(1:ℝ)/2) t).log (mg_pos r s t).ne'
  have he := (h.sub_const (log ((r+s).choose r))).fun_sub
    ((hasDerivAt_id' t).mul_const (mid r s))
  convert he using 1
  · rfl
  unfold mean
  ring

theorem mgLog_quadratic (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (hc : rightCoeff r s < c) :
    ∃ η > 0, ∀ t, |t| ≤ η → mgLog r s t ≤ c*t^2 := by
  have dg := (mean_diff r s (-(1:ℝ)/2) 0).sub_const (mid r s)
  have hu : -2 * (-(1:ℝ)/2) * variance r s (-(1:ℝ)/2) 0 < 2*c := by
    rw [var_mid hr hs hk]
    unfold rightCoeff at hc
    linarith
  simpa only [sub_zero] using quadratic (Eventually.of_forall (mgLog_diff r s)) dg
    (by simp [mgLog,mg_zero]) (by simp [mean_mid hr hs]) hu
end
end Occupy
