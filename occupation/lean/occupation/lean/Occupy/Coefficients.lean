module
public import Occupy.Ratio

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

open Finset

def term (r s : ℕ) (c u : ℝ) (i : ℕ) : ℝ :=
  (r.choose i : ℝ) * s.choose i * exp (-2*c*u*i)
def mass (r s : ℕ) (c u : ℝ) :=
  ∑ i ∈ range (r+1), term r s c u i
def first (r s : ℕ) (c u : ℝ) :=
  ∑ i ∈ range (r+1), (i:ℝ) * term r s c u i
def second (r s : ℕ) (c u : ℝ) :=
  ∑ i ∈ range (r+1), (i:ℝ)^2 * term r s c u i

variable (r s : ℕ) (c u : ℝ)

theorem term_zero : term r s c u 0 = 1 := by simp [term]

theorem mass_pos : 0 < mass r s c u := by
  rw [mass,sum_range_succ',term_zero]
  exact add_pos_of_nonneg_of_pos (sum_nonneg (fun _ _ => by unfold term; positivity)) one_pos

theorem mass_zero : mass r s c 0 = ((r+s).choose r : ℝ) := by
  have h := Nat.add_choose_eq s r r
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => s.choose i * r.choose j),
    add_comm s r] at h
  rw [mass,h]
  push_cast
  refine sum_congr rfl (fun i hi => ?_)
  rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  simp [term,mul_comm]

theorem choose_step (n i : ℕ) :
    (n.choose (i+1) : ℝ)*((i:ℝ)+1) = (n.choose i:ℝ)*((n:ℝ)-i) := by
  by_cases hi : i ≤ n
  · have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub hi] at h
    exact h
  · simp [Nat.choose_eq_zero_of_lt (show n < i+1 by omega),
      Nat.choose_eq_zero_of_lt (show n < i by omega)]

theorem recurrence (i : ℕ) :
    (↑(i+1:ℕ) : ℝ)^2 * term r s c u (i+1) =
       weight c u * (r-(i:ℝ)) * (s-(i:ℝ)) * term r s c u i := by
  unfold term weight
  push_cast
  rw [mul_add,mul_one,exp_add]
  calc
    _ = ((r.choose (i+1):ℝ)*(i+1:ℝ)) * ((s.choose (i+1):ℝ)*(i+1:ℝ)) *
        exp (-2*c*u*i) * exp (-2*c*u) := by ring
    _ = _ := by rw [choose_step,choose_step];ring

theorem moment_rule :
    second r s c u = weight c u *
     (r*(s:ℝ)*mass r s c u - (r+(s:ℝ))*first r s c u + second r s c u) := by
  conv_lhs => rw [second,sum_range_succ',Nat.cast_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),
                zero_mul,add_zero]
  have zero : (↑(r+1:ℕ):ℝ)^2 * term r s c u (r+1) = 0 := by
    rw [recurrence,sub_self]; ring
  rw [← add_zero (∑ i ∈ range r, (↑(i+1:ℕ):ℝ)^2 * term r s c u (i+1)),← zero]
  rw [← sum_range_succ (fun i => (↑(i+1:ℕ):ℝ)^2 * term r s c u (i+1))]
  rw [mass,first,second,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [recurrence]
  ring

end
end Occupy

