module
public import Erasure.Branch

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

theorem root_exists : ∃ t ∈ Probability, balancePoly t = 0 := by
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) (f := balancePoly)
    (show Continuous balancePoly by unfold balancePoly;fun_prop).continuousOn
  norm_num [balancePoly,Set.mem_Icc]

def tie := root_exists.choose

def threshold := rate tie

theorem tie_mem : tie ∈ Probability := root_exists.choose_spec.1
theorem tie_eq : balancePoly tie = 0 := root_exists.choose_spec.2

theorem tie_unique (h : x ∈ Probability) : balancePoly x = 0 ↔ x = tie := by
  rw [← tie_eq]
  exact balance_up.injOn.eq_iff h tie_mem

theorem x_bracket : 0.4322626390593 < tie ∧ tie < 0.4322626390594 := by
  constructor
  · apply (balance_up.lt_iff_lt (by norm_num [Probability] : (0.4322626390593:ℝ) ∈ Probability)
      tie_mem).mp
    rw [tie_eq]
    norm_num [balancePoly]
  apply (balance_up.lt_iff_lt tie_mem (by norm_num [Probability] : (0.4322626390594:ℝ) ∈ Probability)).mp
  rw [tie_eq]
  norm_num [balancePoly]

theorem tie_high : tie ∈ Set.Icc (0.43:ℝ) 1 :=
  ⟨by linarith [x_bracket.1],tie_mem.2⟩

theorem rate_bracket : 0.4881508841915 < threshold ∧ threshold < 0.4881508841917 := by
  constructor
  · exact lt_trans (b := rate 0.4322626390593) (by norm_num [rate,response])
      (rate_up (by norm_num [Set.mem_Icc]) tie_high x_bracket.1)
  exact lt_trans (b := rate 0.4322626390594)
    (rate_up tie_high (by norm_num [Set.mem_Icc]) x_bracket.2) (by norm_num [rate,response])

theorem tie_fixed : tie = threshold * response tie^2 := by
  have hh := response_pos (show 0 < tie by linarith [tie_high.1]) tie_mem.2
  exact (div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')).symm

theorem fixed_value (h : x = ε*response x^2) :
    value ε x = x^2 * balancePoly x / 2 := by
  rw [value,pow_succ (response x) 2,← mul_assoc,← h,checkCost,response,balancePoly]
  norm_num
  ring

theorem linear_value (ε : ℝ) : value ε tie = (ε-threshold)*response tie ^ 3 := by
  have ht := fixed_value tie_fixed
  rw [tie_eq,mul_zero,zero_div,value] at ht
  unfold value
  linarith


end
end OnePool.Erasure
