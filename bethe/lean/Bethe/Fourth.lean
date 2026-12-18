module
public import Bethe.Comparison

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

def eps (R : ℕ) := (log (2+R:ℝ)/(R:ℝ)) ^ (1/4:ℝ)
def eta (R : ℕ) := eps R / 2
def delta (R : ℕ) := 1/(4 * R * (eps R)^3)

variable {R : ℕ}

theorem log_two_half : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
  rw [log_inv] at h
  norm_num at h
  linarith

theorem log_radius (R : ℕ) : (1:ℝ)/2 ≤ log (2+R:ℝ) :=
  log_two_half.trans (log_le_log (by norm_num) (by simp))

theorem eps_pos (hr : 0 < R) : 0 < eps R := by
  have h : 0 < log (2+R:ℝ) := (by norm_num : (0:ℝ)<1/2).trans_le (log_radius R)
  exact Real.rpow_pos_of_pos (by positivity) _

theorem eps_pow (hr : 0 < R) : (eps R)^4 = log (2+R:ℝ) / R := by
  have h : 0 < log (2+R:ℝ) := (by norm_num : (0:ℝ)<1/2).trans_le (log_radius R)
  unfold eps
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem eps_eq (hr : 0 < R) : (eps R)^4 * R = log (2+R:ℝ) := by
  rw [eps_pow hr,div_mul_cancel₀ _ (by positivity)]

theorem eps_two (hr : 0 < R) : eps R ≤ 2 := by
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
  rw [eps_pow hr,div_le_iff₀ (by positivity : (0:ℝ) < R)]
  have h : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hr)
  linarith only [h,log_le_sub_one_of_pos (show (0:ℝ)<2+R by positivity)]

theorem eta_pos (hr : 0 < R) : 0 < eta R := half_pos (eps_pos hr)
theorem eta_le (hr : 0 < R) : eta R ≤ 1 := by unfold eta; linarith only [eps_two hr]
theorem delta_pos (hr : 0 < R) : 0 < delta R := by have := eps_pos hr;unfold delta;positivity

theorem delta_log (hr : 0 < R) : delta R * log (2+R:ℝ) = eps R / 4 := by
  have := eps_pos hr
  rw [← eps_eq hr,delta];field_simp

theorem delta_le (hr : 0 < R) : delta R ≤ 1 := by
  have ht := mul_le_mul_of_nonneg_left (log_radius R) (delta_pos hr).le
  linarith only [ht,delta_log hr,eps_two hr]

theorem loss_scale (hr : 0 < R) : lossCap (delta R) ≤ 5 * eps R := by
  have h2 := pow_le_pow_left₀ (eps_pos hr).le (eps_two hr) 3
  have h : -log (delta R) ≤ 6*log (2+R:ℝ) := by
    rw [← log_inv,delta,one_div,inv_inv]
    have hn : 0 < 4 * (R:ℝ) * eps R ^ 3 := by have := eps_pos hr; positivity
    have hl := log_le_log hn (show 4 * (R:ℝ) * eps R ^ 3 ≤ 2^5 * (R:ℝ) by
      linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg R : (0:ℝ) ≤ R)])
    rw [log_mul (show (2:ℝ)^5 ≠ 0 by positivity) (show (R:ℝ) ≠ 0 by positivity),log_pow] at hl
    norm_num at hl
    linarith only [hl,log_le_log (show (0:ℝ)<R by positivity) (show (R:ℝ) ≤ 2+R by linarith),
      log_le_log (show (0:ℝ)<2 by norm_num) (show 2 ≤ (2+R:ℝ) by simp)]
  have hh : 2-log (delta R) ≤ 10*log (2+R:ℝ) := by linarith only [h,log_radius R]
  unfold lossCap
  linarith only [mul_le_mul_of_nonneg_left hh (delta_pos hr).le,delta_log hr]

theorem exp_scale (hr : 0 < R) : exp (-(eta R * R / 2)) ≤ 32*eps R := by
  have he := eps_pos hr
  have hn : 0 < eta R * R / 2 := by have := eta_pos hr; positivity
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h2 := pow_le_pow_left₀ he.le (eps_two hr) 2
  have ht := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (eps R)^2 * R by positivity)
  have hl : 1 ≤ (eta R * R / 2)*(32*eps R) := by
    unfold eta
    linarith only [ht,eps_eq hr,log_radius R]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (eta R * R / 2))
    (show 0 ≤ 32*eps R by positivity)
  linarith only [hl,hh,he]

theorem cost_scale (hr : 0 < R) (d : ℕ) (c : ℝ) :
    rateCost d R c (eta R) (delta R) / eta R = 64*d*Model.coeff c*eps R := by
  have := eps_pos hr
  unfold rateCost eta delta
  field_simp
  ring

end
end Bethe
