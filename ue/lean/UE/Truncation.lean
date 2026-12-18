module
public import UE.Capacity
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}
variable {x z : ℝ}

/-- Mean of a Poisson variable conditional on being at least two. -/
def truncMean (z : ℝ) := z*(exp z-1)/(exp z-1-z)

theorem tpos (hz : 0 < z) : 0 < exp z-1-z := by linarith only [add_one_lt_exp hz.ne']

theorem trunc_deriv (hz : 0 < z) :
    HasDerivAt truncMean (((exp z-1)^2 - z^2*exp z)/(exp z-1-z)^2) z := by
  have he := (hasDerivAt_exp z).sub_const 1
  have h := ((hasDerivAt_id' z).fun_mul he).fun_div
    (he.fun_sub (hasDerivAt_id' z)) (tpos hz).ne'
  convert h using 1
  · rfl
  ring

theorem trunc_deriv_pos (hp : 0 < z) : 0 < deriv truncMean z := by
  rw [(trunc_deriv hp).deriv]
  refine div_pos (sub_pos.mpr ?_) (sq_pos_of_pos (tpos hp))
  have hs := Real.self_lt_sinh_iff.mpr (half_pos hp)
  rw [Real.sinh_eq] at hs
  have ht := mul_lt_mul_of_pos_right hs (exp_pos (z/2))
  have he : exp (z/2) * exp (z/2) = exp z := by rw [← exp_add,add_halves]
  have hi : exp (-(z/2)) * exp (z/2) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  have hx : z * exp (z/2) < exp z-1 := by linarith only [ht,he,hi]
  rw [← he]
  have hsq := pow_lt_pow_left₀ hx (by positivity) (show (2:ℕ) ≠ 0 from by decide)
  rw [mul_pow,pow_two (exp _),he] at hsq
  rw [he]
  exact hsq

theorem trunc_inc : StrictMonoOn truncMean (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun z hz => (trunc_deriv hz).continuousAt.continuousWithinAt) ?_
  intro z hz
  have hp : 0 < z := interior_subset hz
  exact trunc_deriv_pos hp

theorem exp_seven : 7 < exp 2 := by
  rw [show (2:ℝ) = 1+1 from by norm_num,exp_add]
  nlinarith only [exp_one_gt_d9]

theorem trunc_under : truncMean 2 < 3 := by
  rw [truncMean,div_lt_iff₀ (tpos (by norm_num : (0:ℝ)<2))]
  linarith only [exp_seven]

theorem trunc_over (hz : 0 < z) : z < truncMean z := by
  rw [truncMean,lt_div_iff₀ (tpos hz)]
  linarith only [sq_pos_of_pos hz]

theorem root_exists (hk : 3 ≤ k) :
    ∃! z, 0 < z ∧ truncMean z = k := by
  have ht : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0:ℝ) < k := by linarith
  have hl : (2:ℝ) ≤ k := by linarith
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hl
    (show ContinuousOn truncMean (Set.Icc (2:ℝ) k) from fun z hz =>
      (trunc_deriv (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hz.1)).continuousAt.continuousWithinAt)
    (show (k:ℝ) ∈ Set.Icc (truncMean 2) (truncMean k) from
      ⟨trunc_under.le.trans ht,(trunc_over hn).le⟩)
  have hp : 0 < z := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hz.1
  exact ⟨z,⟨hp,he⟩,fun x hx => trunc_inc.injOn hx.1 hp (hx.2.trans he.symm)⟩

theorem root_two (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) : 2 < z := by
  apply (trunc_inc.lt_iff_lt (by exact (show (0:ℝ) < 2 from by norm_num)) hz).mp
  rw [he]
  exact trunc_under.trans_le (by exact_mod_cast hk)

end
end UE

