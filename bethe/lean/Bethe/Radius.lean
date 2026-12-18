module
public import Bethe.FieldIntegral

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical

variable {c W t : ℝ} {R k : ℕ}


/-- R for q below two, and its square root at q = 2. -/
def denomR (c : ℝ) (R : ℕ) := if c < 1 then (R:ℝ) else sqrt R
def radiusError (c : ℝ) (R : ℕ) := log (2+R:ℝ) / denomR c R
def cutC (c W : ℝ) := 2 + 8 / speed c W
def cutField (c W : ℝ) (R : ℕ) := cutC c W * radiusError c R

theorem denomR_pos (c : ℝ) (hr : 0 < R) : 0 < denomR c R := by
  unfold denomR;split <;> positivity

theorem denomR_le (c : ℝ) (hr : 0 < R) : denomR c R ≤ R := by
  unfold denomR
  split
  · exact le_rfl
  have ha : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity)]
  nlinarith

theorem radius_pos (c : ℝ) (hr : 0 < R) : 0 < radiusError c R :=
  div_pos (by linarith only [log_radius R]) (denomR_pos c hr)

theorem cutC_le (c : ℝ) (hW : 0 ≤ W) : 2 ≤ cutC c W :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (speed_pos c hW).le)

theorem cutC_speed (c : ℝ) (hW : 0 ≤ W) : 8 ≤ speed c W * cutC c W := by
  rw [cutC,mul_add,mul_div_cancel₀ _ (speed_pos c hW).ne']
  exact le_add_of_nonneg_left (by have := speed_pos c hW;positivity)

theorem cutC_log (c : ℝ) (hW : 0 ≤ W) (R : ℕ) : 1 ≤ cutC c W * log (2+R:ℝ) :=
  (show (1:ℝ) = 2*(1/2) by norm_num).trans_le
    (mul_le_mul (cutC_le _ hW) (log_radius _) (by norm_num) (by linarith [cutC_le c hW]))

theorem cutField_pos (c : ℝ) (hW : 0 ≤ W) (hr : 0 < R) : 0 < cutField c W R :=
  mul_pos (by linarith only [cutC_le c hW]) (radius_pos _ hr)

theorem cutField_R (c : ℝ) (hW : 0 ≤ W) (hr : 0 < R) : 1 ≤ cutField c W R * R := by
  have hh := mul_le_mul_of_nonneg_left (denomR_le c hr) (cutField_pos c hW hr).le
  rw [cutField,radiusError,mul_assoc,div_mul_cancel₀ _ (denomR_pos c hr).ne'] at hh
  exact (cutC_log c hW _).trans hh

theorem rate_R (c : ℝ) (hW : 0 ≤ W) (hr : 0 < R) :
    8 * log (2+R:ℝ) ≤ rate c W (cutField c W R) * R := by
  have hh := mul_le_mul_of_nonneg_right (cutC_speed c hW)
    (by linarith only [log_radius R] : 0 ≤ log (2+R:ℝ))
  rw [mul_assoc] at hh
  refine hh.trans ?_
  rw [rate,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (speed_pos c hW).le
  unfold cutField radiusError denomR
  split
  · rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [← mul_div_assoc,div_pow,sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact le_self_pow₀ (cutC_log _ hW _) (by decide)

theorem exp_radius (R : ℕ) : exp (-(2*log (2+R:ℝ))) = 1 / (2+R:ℝ)^2 := by
  rw [exp_neg,two_mul,exp_add,exp_log (by positivity),pow_two,one_div]

theorem spread_R (c : ℝ) (hW : 0 ≤ W) (hr : 2 ≤ R) :
    spread c W (cutField c W R) (R-1) ≤ 4*(2+W) / denomR c R := by
  have h0 : 0 < R := by omega
  have ht := cutField_pos c hW h0
  have hu := rate_pos c hW ht
  have he : exp (-((R-1:ℕ):ℝ)*rate c W (cutField c W R)) ≤ 1/(2+R:ℝ)^2 := by
    rw [← exp_radius,exp_le_exp]
    have ha : (R:ℝ) ≤ 2*((R-1:ℕ):ℝ) := by exact_mod_cast (show R ≤ 2*(R-1) by omega)
    linarith only [mul_le_mul_of_nonneg_right ha hu.le,rate_R c hW h0,log_radius R]
  have hs : initialSpread W (cutField c W R) ≤ 4*(2+W)*R := by
    rw [initialSpread,div_le_iff₀ ht,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by rw [mul_comm];exact cutField_R c hW h0)
  refine (mul_le_mul he hs (initial_pos hW ht).le (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (denomR_pos c h0)]
  have hp : (R:ℝ) * denomR c R ≤ (2+R:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left (denomR_le c h0) (Nat.cast_nonneg _)).trans (by nlinarith)
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*(2+W) by positivity)]

end
end Bethe
