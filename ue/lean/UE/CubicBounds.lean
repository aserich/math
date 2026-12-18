module
public import UE.Bracket

@[expose] public section
open UE UE.Statement Real Finset
namespace UE.Predicate
set_option maxHeartbeats 800000
theorem exp_bounds :
    8.577307 < exp 2.14912 ∧ exp 2.14913 < 8.577393 := by
  have l := exp_bound (x := 0.14912) (by norm_num) (n:=10) (by decide)
  have h := exp_bound (x := 0.14913) (by norm_num) (n:=10) (by decide)
  norm_num [abs_le,Finset.sum_range_succ,Nat.factorial] at l h
  rw [show (2.14912:ℝ) = 1+1+0.14912 by norm_num,
      show (2.14913:ℝ) = 1+1+0.14913 by norm_num,exp_add,exp_add,exp_add,exp_add]
  constructor
  · have hh' : 1.160812278 < exp 0.14912 := by linarith
    grw [← exp_one_gt_d9,← exp_one_gt_d9,← hh']
    norm_num
  have hh : exp 0.14913 < 1.160823887 := by linarith
  grw [exp_one_lt_d9,exp_one_lt_d9,hh]
  norm_num

theorem intermediate {z : ℝ} (hz : 0 < z) (he : truncMean z = 3) :
    2.14912 < z ∧ z < 2.14913 ∧
    0.9179 < (2.14912:ℝ)/(3*(1-1/8.577393)^2) ∧
    (2.14912:ℝ)/(3*(1-1/8.577393)^2) < g 3 z ∧
    g 3 z < (2.14913:ℝ)/(3*(1-1/8.577307)^2) ∧
    (2.14913:ℝ)/(3*(1-1/8.577307)^2) < 0.9180 := by
  have hl : 2.14912 < z := by
    by_contra! h
    have hh := trunc_inc.monotoneOn hz (show (0:ℝ) < 2.14912 by norm_num) h
    rw [he,truncMean,le_div_iff₀ (tpos (by norm_num : (0:ℝ)<2.14912))] at hh
    linarith only [hh,exp_bounds.1]
  have hr : z < 2.14913 := by
    by_contra! h
    have hh := trunc_inc.monotoneOn (show (0:ℝ)<2.14913 by norm_num) hz h
    rw [he,truncMean,div_le_iff₀ (tpos (by norm_num : (0:ℝ)<2.14913))] at hh
    linarith only [hh,exp_bounds.2]
  have hL := exp_bounds.1.trans (exp_lt_exp.mpr hl)
  have hR := (exp_lt_exp.mpr hr).trans exp_bounds.2
  have h1 : 1 - 1/8.577307 < 1 - exp (-z) := by
    rw [exp_neg,← one_div]
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by norm_num) hL) _
  have h2 : 1 - exp (-z) < 1 - 1/8.577393 := by
    rw [exp_neg,← one_div]
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (exp_pos _) hR) _
  have lo : 0 < 1 - exp (-z) := lt_trans (by norm_num) h1
  have pos : 0 < 3*(1-exp (-z))^2 := by positivity
  refine ⟨hl,hr,by norm_num,?_,?_,by norm_num⟩
  · simp only [g,Nat.cast_ofNat,show 3-1=(2:ℕ) by decide,lt_div_iff₀ pos]
    linarith only [hl,pow_lt_pow_left₀ h2 lo.le (by decide : (2:ℕ) ≠ 0)]
  · simp only [g,Nat.cast_ofNat,show 3-1=(2:ℕ) by decide,div_lt_iff₀ pos]
    linarith only [hr,pow_lt_pow_left₀ h1 (by norm_num) (by decide : (2:ℕ) ≠ 0)]
end UE.Predicate
