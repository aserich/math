module
public import UE.Statement

@[expose] public section
namespace UE.Statement
open Real Finset
noncomputable section

/-- Rational enclosures, using the exponential series at arguments below 0.15. -/
theorem exponential_bracket :
    8.57730 < exp 2.14912 ∧ exp 2.14913 < 8.57740 := by
  have l := exp_bound (x := 0.14912) (by norm_num) (n:=7) (by decide)
  have h := exp_bound (x := 0.14913) (by norm_num) (n:=7) (by decide)
  norm_num [abs_le,Finset.sum_range_succ,Nat.factorial] at l h
  rw [show (2.14912:ℝ) = 1+1+0.14912 by norm_num,
      show (2.14913:ℝ) = 1+1+0.14913 by norm_num,exp_add,exp_add,exp_add,exp_add]
  constructor
  · have hh' : 1.160812 < exp 0.14912 := by linarith
    grw [← exp_one_gt_d9,← exp_one_gt_d9,← hh']
    norm_num
  have hh : exp 0.14913 < 1.160824 := by linarith
  grw [exp_one_lt_d9,exp_one_lt_d9,hh]
  norm_num

/-- The cubic-density root, with an explicit existence and uniqueness check. -/
theorem cubic :
    ∃! z : ℝ, 0 < z ∧ z*(exp z-1)/(exp z-1-z) = 3 ∧
      0.9179 < g 3 z ∧ g 3 z < 0.9180 := by
  obtain ⟨z,⟨hz,he⟩,hu⟩ := root_exists (k:=3) le_rfl
  norm_num at he hu
  refine ⟨z,⟨hz,he,?_⟩,fun y hy => hu y hy.1 hy.2.1⟩
  have hl : 2.14912 < z := by
    by_contra! h
    have hh := trunc_inc.monotoneOn hz (show (0:ℝ) < 2.14912 by norm_num) h
    rw [he,truncMean,le_div_iff₀ (tpos (by norm_num : (0:ℝ)<2.14912))] at hh
    linarith only [hh,exponential_bracket.1]
  have hr : z < 2.14913 := by
    by_contra! h
    have hh := trunc_inc.monotoneOn (show (0:ℝ)<2.14913 by norm_num) hz h
    rw [he,truncMean,div_le_iff₀ (tpos (by norm_num : (0:ℝ)<2.14913))] at hh
    linarith only [hh,exponential_bracket.2]
  have hL := exponential_bracket.1.trans (exp_lt_exp.mpr hl)
  have hR := (exp_lt_exp.mpr hr).trans exponential_bracket.2
  have h1 : 1 - 1/8.57730 < 1 - exp (-z) := by
    rw [exp_neg,← one_div]
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by norm_num) hL) _
  have h2 : 1 - exp (-z) < 1 - 1/8.57740 := by
    rw [exp_neg,← one_div]
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (exp_pos _) hR) _
  have lo : 0 < 1 - exp (-z) := lt_trans (by norm_num) h1
  have pos : 0 < 3*(1-exp (-z))^2 := by positivity
  simp only [g,Nat.cast_ofNat,show 3-1=(2:ℕ) by decide,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · linarith only [hl,pow_lt_pow_left₀ h2 lo.le (by decide : (2:ℕ) ≠ 0)]
  linarith only [hr,pow_lt_pow_left₀ h1 (by norm_num) (by decide : (2:ℕ) ≠ 0)]

end
end UE.Statement
