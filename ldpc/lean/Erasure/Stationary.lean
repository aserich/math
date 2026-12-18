module
public import Erasure.Tie

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

theorem val_deriv (ε x : ℝ) :
    HasDerivAt (value ε) (15*(1-x)^4*(ε*response x^2-x)) x := by
  let d := hasDerivAt_id' x
  have hc : HasDerivAt (checkCost 6) (30*x*(1-x)^4) x := by
    convert (((d.const_sub 1).pow 6).const_sub 1).sub
      ((d.const_mul 6).mul ((d.const_sub 1).pow 5)) using 1
    · ext;simp [checkCost]
    norm_num
    ring
  convert (((response_deriv x).pow 3).const_mul ε).sub (hc.div_const 2) using 1
  · rfl
  norm_num
  ring

@[simp] theorem zero_value (ε : ℝ) : value ε 0 = 0 := by
  norm_num [value,checkCost,response]

theorem endpoint (he : 0 ≤ ε) (ht : ε < 1) : value ε 1 < value ε ε := by
  have hp := sub_pos.mpr ht
  have hr : 0 ≤ 3-(1-ε)^5 := by
    linarith [show (1-ε)^5 ≤ 1 from pow_le_one₀ hp.le (by linarith)]
  have heq : value ε ε - value ε 1 = (1-ε)^6/2 + ε*(1-ε)^10*(3-(1-ε)^5) := by
    unfold value checkCost response
    norm_num
    ring
  rw [← sub_pos,heq]
  positivity

theorem stationary (he : ε ∈ Probability) (hx : x ∈ Probability)
    (hm : IsMaxOn (value ε) Probability x) : x = ε*response x^2 := by
  obtain ⟨hl,hu⟩ := hx
  rcases hl.eq_or_lt with h|h
  · simp [← h,response]
  rcases hu.eq_or_lt with he'|he'
  · subst x
    rcases he.2.eq_or_lt with hε|hε
    · simp [hε,response]
    exact ((endpoint he.1 hε).not_ge (hm he)).elim
  have heq := (hm.isLocalMax (Icc_mem_nhds h he')).hasDerivAt_eq_zero (val_deriv ε x)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
    (by have := sub_pos.mpr he';positivity))).symm

theorem maximum_branch (he : ε ∈ Probability) (hx : x ∈ Probability)
    (hm : IsMaxOn (value ε) Probability x) (h : 0 < x) :
    tie ≤ x ∧ rate x = ε := by
  have hz : value ε 0 ≤ value ε x := hm (Set.left_mem_Icc.mpr zero_le_one)
  have heq := stationary he hx hm
  rw [zero_value,fixed_value heq] at hz
  have hh : 0 ≤ balancePoly x := nonneg_of_mul_nonneg_right
    (by linarith : 0 ≤ x^2*balancePoly x) (by positivity)
  have hs := response_pos h hx.2
  exact ⟨(balance_up.le_iff_le tie_mem hx).mp (by rwa [tie_eq]),
    (div_eq_iff (by positivity : response x ^ 2 ≠ 0)).mpr heq⟩


end
end OnePool.Erasure
