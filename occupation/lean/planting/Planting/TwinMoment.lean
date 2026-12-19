module
public import Planting.DualStatement

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

open Occupy.Planting

/-- At each fixed cutoff, the all-real generating identity also gives
a finite fourth moment. This controls the cost of dropping non-simple tuples. -/
theorem estimate_fourth (P : Params r s d) (h L : ℕ) :
    ∃ c : ℝ, Tendsto (fun X => av (univ : Finset (Wire X))
      (fun e => (estimate h L e ^ 2)^2)) (large r s d) (𝓝 c) := by
  let k := r+s
  let u := fun i => (1 + doubled k i)^2-1
  let a := (exp (drift d k h)^2 * exp (-(2 * drift d k (h+L))))^2
  refine ⟨_, ((ordinary_generating P (h+L) u).const_mul a).congr fun X => ?_⟩
  rw [← mul_av]
  refine av_congr fun e _ => ?_
  rw [estimate_eq X,mul_pow,predicted_square,← mul_assoc,mul_pow,square_pgf]

theorem retain_energy (P : Params r s d) (L : ℕ) :
    Tendsto (fun X => av (keep X) (fun e => estimate (start d) L e ^ 2)) (large r s d)
      (𝓝 (budget d (r+s) (start d+L) / budget d (r+s) (start d))) := by
  let h := start d
  let g (X : Batch r s d) (e : Wire X) := estimate h L e^2
  refine trimmed P g g (fun X e => (abs_of_nonneg (sq_nonneg _)).le)
    ?_ (estimate_limit P h L)
  obtain ⟨_,hm⟩ := estimate_fourth P h L
  have he := (hm.mul (spacing_limit P 2)).sqrt
  rw [mul_zero,sqrt_zero] at he
  refine squeeze_zero (fun X => av_nonneg fun e _ =>
    mul_nonneg (sq_nonneg _) (by split <;> norm_num)) ?_ he
  intro X
  let I := fun e : Wire X => if ¬Spaced 2 e then (1:ℝ) else 0
  have hh (e) : I e^2 = I e := by unfold I; split <;> norm_num
  have hp : prob (univ : Finset (Wire X)) (fun e => ¬Spaced 2 e) = av univ I :=
    av_congr fun e _ => by by_cases hs : Spaced 2 e <;> simp [I,hs]
  have hc := av_cauchy univ (g X) I
  simp only [hh] at hc
  rw [hp]
  exact le_sqrt_of_sq_le hc

theorem retained_second (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    Tendsto (fun X => av (keep X) (fun e => rescale X e ^2)) (large r s d)
      (𝓝 (Statement.ratioConstant d (r+s) (start d))) := by
  rw [← Statement.second_formula P]
  exact scaled_limit P sub (start d) keep (retain_tilt P) (mass_limit P) (retain_energy P)

end
end Occupy.Dual
