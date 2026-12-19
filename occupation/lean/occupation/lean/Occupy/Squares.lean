module
public import Occupy.Exclusion

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

variable {I : Type} {S : Finset I} {f g : I → ℝ}
open scoped Classical

theorem av_cauchy (S : Finset I) (f g : I → ℝ) :
    (av S (fun x => f x * g x))^2 ≤
      av S (fun x => (f x)^2) * av S (fun x => (g x)^2) := by
  rw [av,av,av,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq S f g) (sq_nonneg _)

theorem av_abs (S : Finset I) (f : I → ℝ) :
    |av S f| ≤ av S (fun x => |f x|) := by
  rw [av,av,abs_div,abs_of_nonneg (a:=(S.card:ℝ)) (by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem av_root (hS : S.Nonempty) (f : I → ℝ) :
    av S (fun x => |f x|) ≤ √(av S (fun x => (f x)^2)) := by
  have hh := av_cauchy S (fun x => |f x|) (fun _ => 1)
  simp only [one_pow,sq_abs,mul_one,av_const hS] at hh
  exact le_sqrt_of_sq_le hh

theorem av_restrict [Fintype I] (S : Finset I) (hf : ∀ i, 0 ≤ f i) :
    av S f ≤ av univ f / prob univ (fun i => i ∈ S) := by
  rw [av_leave I S]
  refine div_le_div_of_nonneg_right (av_mono ?_) (prob_nn _ _)
  intro i _
  split
  · exact le_rfl
  · exact hf i
end
end Occupy
