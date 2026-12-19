module
public import Occupy.Tilt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

open MeasureTheory

/-- Turn an upper bound for a finite exponential sum into a quadratic
    moment bound with no approximation of point probabilities. -/
theorem square_bound {m a b c : ℝ} (hm : 0 < m) (ha : 0 < a) (hp : 0 < 1-4*a*b)
    (w z : ℕ → ℝ) (S : Finset ℕ)
    (h : ∀ u : ℝ, ∑ j ∈ S, w j * exp (m * u * z j) ≤ c * exp (m * b * u^2)) :
    ∑ j ∈ S, w j * exp (m * a * (z j)^2) ≤ c / √(1-4*a*b) := by
  let x := m/(4*a)
  let p := 1-4*a*b
  have hx : 0 < x := by unfold x; positivity
  have hpx : 0 < x*p := mul_pos hx hp
  let F (i : ℕ) (u : ℝ) := w i * exp (m*a*(z i)^2) * exp (-x * (u-2*a*z i)^2)
  have hf (i : ℕ) (_ : i ∈ S) : Integrable (F i) :=
    ((integrable_exp_neg_mul_sq hx).comp_sub_right (2*a*z i)).const_mul _
  have g : (fun t => ∑ i ∈ S, F i t) ≤ (fun t => c * exp (-(x*p)*t^2)) := by
    intro t
    refine le_trans (b:= (∑ j ∈ S, w j * exp (m * t * z j)) * exp (-x*t^2)) ?_
      ((mul_le_mul_of_nonneg_right (h t) (exp_pos _).le).trans_eq ?_)
    · rw [sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      unfold F
      rw [mul_assoc,mul_assoc (w i) (exp (m*t*z i)),← exp_add,← exp_add]
      congr 2
      unfold x
      field_simp
      ring
    · rw [mul_assoc,← exp_add]
      congr 2
      unfold x p
      field_simp
      ring
  have h0 := integral_mono (integrable_finsetSum S hf)
    ((integrable_exp_neg_mul_sq hpx).const_mul c) g
  rw [integral_finsetSum S hf,integral_const_mul,integral_gaussian] at h0
  have hi (i : ℕ) : ∫ t : ℝ, F i t = w i * exp (m*a*(z i)^2) * √(π / x) := by
    unfold F
    rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ => exp (-x*t^2)),
      integral_gaussian]
  simp_rw [hi] at h0
  rw [← sum_mul,← div_div,Real.sqrt_div (by positivity) p] at h0
  apply le_of_mul_le_mul_right _ (show 0 < √(π/x) by positivity)
  exact h0.trans_eq (by ring)
end
end Occupy
