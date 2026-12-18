module
public import Bethe.RegularFormula

@[expose] public section
namespace Bethe.Bimodal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

def polynomial (t : ℝ) :=
  ∑ k ∈ range 10, 2 * (1/(2*(k:ℝ)+1)) * t^(2*k+1)

theorem majorant {t : ℝ} (ht : |t| ≤ 1/2) (i : ℕ) :
    ‖2 * (1/(2*((i+10:ℕ):ℝ)+1)) * t^(2*(i+10)+1)‖ ≤
      (2*(1/21)*(1/2:ℝ)^21)*((1/2:ℝ)^2)^i := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ) * (1/(2*((i+10:ℕ):ℝ)+1)))]
  rw [mul_assoc (2*(1/21:ℝ)),← pow_mul,← pow_add,
    show 21+2*i = 2*(i+10)+1 by omega]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num)
    (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i])) (by norm_num))
      (pow_le_pow_left₀ (abs_nonneg t) ht _) (by positivity) (by positivity)

theorem approximates {y : ℝ} (hy : 0 < y) (ht : |(y-1)/(y+1)| ≤ 1/2) :
    |log y - polynomial ((y-1)/(y+1))| < 1/10000000 := by
  let t := (y-1)/(y+1)
  have he : |t| < 1 := ht.trans_lt (by norm_num)
  have h₁ : 0 < 1+t := by linarith [(abs_lt.mp he).1]
  have h₂ : 0 < 1-t := by linarith [(abs_lt.mp he).2]
  have hm : (1+t)/(1-t) = y := by
    rw [div_eq_iff h₂.ne']
    unfold t
    field_simp
    ring
  have hh := Real.hasSum_log_sub_log_of_abs_lt_one he
  rw [← log_div h₁.ne' h₂.ne',hm] at hh
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ (1/2:ℝ)^2 by norm_num)
    (by norm_num)).mul_left (2*(1/21)*(1/2:ℝ)^21)
  have hz := ((hasSum_nat_add_iff' 10).mpr hh).norm_le_of_bounded hg (majorant ht)
  rw [Real.norm_eq_abs] at hz
  exact hz.trans_lt (by norm_num)

theorem lower_estimate {y a : ℝ} (hy : 0 < y) (ht : |(y-1)/(y+1)| ≤ 1/2)
    (ha : a + 1/10000000 ≤ polynomial ((y-1)/(y+1))) : a < log y := by
  linarith only [ha,(abs_lt.mp (approximates hy ht)).1]

theorem first_estimate : (18042:ℝ)/10000000 < log (5547/5537) := by
  apply lower_estimate (by norm_num) (by norm_num)
  norm_num [polynomial,sum_range_succ]

theorem second_estimate : (76567:ℝ)/100000 < log (243/113) := by
  apply lower_estimate (by norm_num) (by norm_num)
  norm_num [polynomial,sum_range_succ]

theorem third_estimate : -(85619:ℝ)/100000 < log (48/113) := by
  apply lower_estimate (by norm_num) (by norm_num)
  norm_num [polynomial,sum_range_succ]

end
end Bethe.Bimodal
