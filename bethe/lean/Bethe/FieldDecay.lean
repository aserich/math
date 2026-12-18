module
public import Bethe.Accounting

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

variable {c b : ℝ}

theorem site_spin (hc : 0 < c) (b : ℝ) :
    log (exp b+c) = h (spin c b) + b*spin c b + (1-spin c b)*log c := by
  have hp := spin_pos hc b
  have hm := sub_pos.mpr (spin_lt hc b)
  have hz : 0 < exp b+c := by positivity
  have h1 := congrArg log (spin_up hc b)
  have h2 := congrArg log (spin_down hc b)
  rw [log_mul hp.ne' hz.ne',log_exp] at h1
  rw [log_mul hm.ne' hz.ne'] at h2
  unfold h negMulLog
  linarith only [congrArg (fun z => z*spin c b) h1,congrArg (fun z => z*(1-spin c b)) h2]

theorem log_add_exp (b : ℝ) (hc : 0 < c) :
    log (exp b+c) = b + log (1+c*exp (-b)) := by
  have hp : 0 < 1+c*exp (-b) := by positivity
  have he : exp b + c = exp b * (1+c*exp (-b)) := by
    rw [exp_neg]; field_simp
  rw [he,log_mul (exp_pos _).ne' hp.ne',log_exp]

def decay (c : ℝ) := c * (3+2*|log c|)
theorem decay_pos (hc : 0 < c) : 0 < decay c := by unfold decay; positivity

theorem field_decay (hc : 0 < c) (hb : 0 ≤ b) :
    h (spin c b) + |(1-spin c b)*log c| ≤ decay c * exp (-(b/2)) := by
  let x := spin c b
  have hx : 0 ≤ 1-x := (sub_pos.mpr (spin_lt hc b)).le
  have he : 1-x ≤ c*exp (-b) := by
    have ht : 1-x = c/(exp b+c) := (eq_div_iff (by positivity)).mpr (spin_down hc b)
    rw [ht,exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hc.le (exp_pos _) (le_add_of_nonneg_right hc.le)
  have ha := log_le_sub_one_of_pos (show 0 < 1+c*exp (-b) by positivity)
  have hh : h x + |(1-x)*log c| ≤ c*exp (-b) * (1+b+2*|log c|) := by
    have h0 := site_spin hc b
    rw [log_add_exp b hc] at h0
    rw [abs_mul,abs_of_nonneg hx]
    change _ = h x + b*x + (1-x)*log c at h0
    linarith only [h0,ha,mul_le_mul_of_nonneg_left (neg_le_abs (log c)) hx,
      mul_le_mul_of_nonneg_right he hb,mul_le_mul_of_nonneg_right he (abs_nonneg (log c))]
  refine hh.trans ?_
  have h1 : exp (-b) ≤ exp (-(b/2)) := exp_le_exp.mpr (by linarith)
  have h2 : exp (-b)*b ≤ 2*exp (-(b/2)) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (b/2)) (exp_pos (-b)).le
    rw [← exp_add,show -b+b/2=-(b/2) by ring] at hh
    linarith only [hh,exp_pos (-b)]
  unfold decay
  linarith only [mul_le_mul_of_nonneg_left h2 hc.le,mul_le_mul_of_nonneg_left h1
    (show 0 ≤ c*(1+2*|log c|) by positivity)]

end
end Bethe
