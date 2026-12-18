module
public import Extremes.Margins

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


theorem bit_gap :
    log 2 - bitInfo signal = -(0.000001 * log 0.000001) - 0.999999 * log 0.999999 := by
  rw [bitInfo,phi,phi,show 1+signal = 2*0.999999 by norm_num [signal],
    show 1-signal = 2*0.000001 by norm_num [signal],
    log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)]
  ring

theorem information_le : bitInfo signal ≤ log 2 := by
  rw [← sub_nonneg,bit_gap]
  have h₁ : log 0.000001 ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  have h₂ : log 0.999999 ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  linarith

theorem information_ge : log 2 - bitInfo signal < 0.000022 * log 2 := by
  have hn : (0:ℝ) < 0.000001 := by norm_num
  have hl : -14 < log 0.000001 := by
    rw [lt_log_iff_exp_lt hn,exp_neg,inv_lt_comm₀ (exp_pos _) hn]
    rw [show (14:ℝ) = (14:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
    exact lt_of_lt_of_le (b:=(2.7182818283:ℝ)^14) (by norm_num)
      (by gcongr; exact exp_one_gt_d9.le)
  have h := phi_nn (by norm_num : (0:ℝ) ≤ 0.999999)
  rw [phi] at h
  rw [bit_gap]
  linarith [log_two_gt_d9]

end
end Selection.Extremes
