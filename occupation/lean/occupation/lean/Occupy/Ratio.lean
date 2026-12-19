module
public import Occupy.Crossing

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

/-- The numerator of the logarithmic derivative comparison. -/
theorem coth_inc : StrictMonoOn (fun t : ℝ => t * cosh t / sinh t) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) := ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).fun_div
    (hasDerivAt_sinh t) (sinh_pos_iff.mpr ht).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun t h =>
    (hd t h).continuousAt.continuousWithinAt) ?_
  intro t ht
  have pos := mem_interior_iff_mem_nhds.mp ht
  have p : 0 < t := mem_of_mem_nhds pos
  rw [(hd t p).deriv]
  apply div_pos _ (sq_pos_of_pos (sinh_pos_iff.mpr p))
  have h := self_lt_sinh_iff.mpr (show 0 < 2*t by positivity)
  rw [sinh_two_mul] at h
  linarith only [h,congrArg (fun y : ℝ => t*y) (cosh_sq_sub_sinh_sq t)]

theorem ratio_dec {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    StrictAntiOn (fun t : ℝ => sinh (a*t) / sinh (b*t)) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) := ((hasDerivAt_id' t).const_mul a).sinh.fun_div
    ((hasDerivAt_id' t).const_mul b).sinh (sinh_pos_iff.mpr (mul_pos (ha.trans hb) ht)).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t h =>
    (hd t h).continuousAt.continuousWithinAt) ?_
  intro t ht
  have pt : 0 < t := interior_subset ht
  have pa := mul_pos ha pt
  have pb := mul_pos (ha.trans hb) pt
  have lt := coth_inc (mem_Ioi.mpr pa) (mem_Ioi.mpr pb) (mul_lt_mul_of_pos_right hb pt)
  have h := (div_lt_div_iff₀ (sinh_pos_iff.mpr pa) (sinh_pos_iff.mpr pb)).mp lt
  rw [(hd t pt).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (sinh_pos_iff.mpr pb))
  apply neg_of_mul_neg_left _ pt.le
  linarith only [h]

def disc (r s u : ℝ) := √((r-s)^2 + 4*r*s*exp (2*u))
def weight (c u : ℝ) := exp (-2*c*u)
def factor (r s c u : ℝ) := disc r s u * ((weight c u - weight 1 u) / (1-weight c u))

theorem disc_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : ℝ) :
    0 < disc r s u := by unfold disc; positivity

theorem disc_sq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : ℝ) :
    disc r s u ^2 = (r-s)^2 + 4*r*s*exp (2*u) := by
  exact sq_sqrt (by positivity)

theorem scaled_sq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : ℝ) :
    (disc r s u * exp (-u))^2 = (r-s)^2 * exp (-2*u) + 4*r*s := by
  have e : exp (2*u) * exp (-2*u) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [mul_pow,disc_sq hr hs, ← exp_nat_mul, show (↑(2:ℕ):ℝ) * -u = -2*u by push_cast;ring]
  linear_combination 4*r*s*e

theorem wlt {c u : ℝ} (hc : 0 < c) (hu : 0 < u) : weight c u < 1 := by
  rw [weight,exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hc) hu

theorem sinh_form (c u : ℝ) :
    (weight c u - weight 1 u) / (1-weight c u) =
     exp (-u) * (sinh ((1-c)*u) / sinh (c*u)) := by
  have d : 1 - weight c u = 2 * exp (-(c*u)) * sinh (c*u) := by
    rw [weight,sinh_eq]
    calc
      _ = exp (-(c*u))*exp (c*u) - exp (-(c*u))*exp (-(c*u)) := by
        rw [← exp_add,← exp_add,neg_add_cancel,exp_zero]; ring_nf
      _ = _ := by ring
  have n : weight c u - weight 1 u =
      2 * exp (-(c*u)) * (exp (-u) * sinh ((1-c)*u)) := by
    rw [weight,weight,sinh_eq]
    calc
      _ = exp (-(c*u))*exp (-u)*exp ((1-c)*u)
        - exp (-(c*u))*exp (-u)*exp (-((1-c)*u)) := by
         rw [← exp_add,← exp_add,← exp_add]; ring_nf
      _ = _ := by ring
  rw [n,d,mul_div_mul_left _ _ (by positivity : 2 * exp (-(c*u)) ≠ 0),mul_div_assoc]

theorem factor_dec {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 1 < 2*c) (hc1 : c < 1) :
    StrictAntiOn (factor r s c) (Ioi 0) := by
  intro u hu v hv huv
  have sc : disc r s v * exp (-v) ≤ disc r s u * exp (-u) := by
    have pos := mul_pos (disc_pos hr hs u) (exp_pos (-u))
    have h := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show -2*v ≤ -2*u by linarith)) (sq_nonneg (r-s))
    nlinarith only [h,scaled_sq hr hs u,scaled_sq hr hs v,pos]
  rw [factor,factor,sinh_form,sinh_form,← mul_assoc,← mul_assoc]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos sc
    (ratio_dec (sub_pos.mpr hc1) (by linarith : 1-c < c) hu hv huv)
    (div_pos (sinh_pos_iff.mpr (mul_pos (sub_pos.mpr hc1) hv))
      (sinh_pos_iff.mpr (mul_pos (by linarith : 0 < c) hv))).le
    (mul_pos (disc_pos hr hs u) (exp_pos (-u)))

end
end Occupy

