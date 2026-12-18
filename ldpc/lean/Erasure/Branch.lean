module
public import Erasure.Limit

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

def response (x : ℝ) := 1-(1-x)^5

def rate (x : ℝ) := x / response x ^ 2

def balancePoly (x : ℝ) := 1-(1-x)^2-2*(1-x)^3-3*(1-x)^4

def value (ε x : ℝ) := ε * response x ^ 3 - checkCost 6 x / 2

theorem response_deriv (x : ℝ) : HasDerivAt response (5*(1-x)^4) x := by
  convert (((hasDerivAt_id' x).const_sub 1).pow 5).const_sub 1 using 1
  · rfl
  norm_num

theorem response_pos (ha : 0 < x) (hb : x ≤ 1) : 0 < response x := by
  exact sub_pos.mpr (pow_lt_one₀ (by linarith : 0 ≤ 1-x) (by linarith) (by norm_num))

theorem rate_deriv (h : x ∈ Set.Icc (0.43:ℝ) 1) :
    HasDerivAt rate ((1-(1-x)^4*(1+9*x))/response x^3) x := by
  have ha := response_pos (show 0 < x by linarith [h.1]) h.2
  convert (hasDerivAt_id' x).div ((response_deriv x).pow 2) (pow_ne_zero _ ha.ne') using 1
  · rfl
  norm_num
  field_simp
  unfold response
  ring

theorem rate_up : StrictMonoOn rate (Set.Icc (0.43:ℝ) 1) := by
  have h (x) (hx : x ∈ Set.Icc (0.43:ℝ) 1) : 0 < deriv rate x := by
    rw [(rate_deriv hx).deriv]
    have hr := response_pos (show 0 < x by linarith [hx.1]) hx.2
    refine div_pos (sub_pos.mpr ?_) (by positivity)
    rcases le_total x 0.7 with he|he
    · refine (mul_le_mul (pow_le_pow_left₀ (by linarith [hx.2] : 0 ≤ 1-x)
        (by linarith [hx.1] : 1-x ≤ 0.57) 4) (by linarith : 1+9*x ≤ 7.3)
        (by linarith [hx.1]) (by positivity)).trans_lt (by norm_num)
    refine (mul_le_mul (pow_le_pow_left₀ (by linarith [hx.2] : 0 ≤ 1-x)
        (by linarith : 1-x ≤ 0.3) 4) (by linarith [hx.2] : 1+9*x ≤ 10)
        (by linarith) (by positivity)).trans_lt (by norm_num)
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (rate_deriv hx).continuousAt.continuousWithinAt)
    fun x hx => h _ (interior_subset hx)

theorem balance_up : StrictMonoOn balancePoly Probability := by
  intro x hx y hy hxy
  have ha : 0 ≤ 1-y := by linarith [hy.2]
  have hb : 1-y < 1-x := by linarith
  unfold balancePoly
  linarith only [pow_lt_pow_left₀ hb ha (by decide : 2 ≠ (0:ℕ)),
    pow_le_pow_left₀ ha hb.le 3,pow_le_pow_left₀ ha hb.le 4]


end
end OnePool.Erasure
