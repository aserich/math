module
public import Extremes.Model

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


theorem first_exp : 0.51158 < exp (-((1/3)*signal*influence blocks (1/2))) := by
  rw [exp_neg,lt_inv_comm₀ (by norm_num) (exp_pos _)]
  have he := exp_bound' (x:=(1/3)*signal*influence blocks (1/2))
    (by norm_num [degree,signal]) (by norm_num [degree,signal]) (n:=9) (by decide)
  refine lt_of_le_of_lt he ?_
  norm_num [degree,signal,sum_range_succ,Nat.factorial]

theorem last_exp (h : a ≤ 0.01) :
    exp (-((1/3)*fidelity signal*influence blocks (1-a))) < 0.01 := by
  have hf : 0.998 ≤ fidelity signal := by
    rw [fidelity,le_sub_comm,sqrt_le_iff]
    norm_num [signal]
  have hi : 4*0.99+11*0.99^10 ≤ influence blocks (1-a) := by
    rw [degree]
    have hu : 0.99 ≤ 1 - a := by linarith
    gcongr
  rw [exp_neg,inv_lt_comm₀ (exp_pos _) (by norm_num)]
  have hh : 4.62 ≤ (1/3)*fidelity signal*influence blocks (1-a) := by
    refine le_trans (b:=(1/3)*0.998*(4*0.99+11*0.99^10)) ?_ ?_
    · norm_num
    · gcongr
  refine lt_of_lt_of_le ?_ (exp_le_exp.mpr hh)
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4.62) 13)
  norm_num [sum_range_succ,Nat.factorial]

end
end Selection.Extremes
