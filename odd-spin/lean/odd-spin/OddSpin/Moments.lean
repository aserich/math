module

public import OddSpin.Average
public import OddSpin.Bivariate
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory
namespace OddSpin.Twist

noncomputable section

/-!
Weighted moment and parity identities. The signed density of one
retained group is the product of its root tilts.
-/

theorem group_moment {p : ℕ} (μ : Fin p → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Fin p → ℝ → ℝ) (j : ℕ) {τ : ℝ} (ht : ∀ i, (∫ x, l i x * x^j ∂μ i) = τ) :
    (∫ x : Fin p → ℝ, (∏ i, l i (x i)) * (∏ i, x i)^j ∂Measure.pi μ) = τ^p := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i y => l i y * y^j)]
  simp [ht]

theorem term_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g x : Ω → ℝ} (hg : Measurable g) (hx : Measurable x)
    (hg' : ∀ i, |g i| ≤ 1) (hx' : ∀ i, |x i| ≤ 1) (n : ℕ) :
    Integrable (fun i => g i * x i^n) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  refine Filter.Eventually.of_forall fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (hg' i)).trans
    (pow_le_one₀ (abs_nonneg _) (hx' i))

theorem integral_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {a : ℝ}
    (hi : Integrable f μ) (hj : Integrable g μ) (he : ∀ i, |f i-g i| ≤ a) :
    |(∫ i, f i ∂μ) - (∫ i, g i ∂μ)| ≤ a := by
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hh := integral_mono (hi.sub hj).norm (integrable_const a)
    (fun i => (Real.norm_eq_abs _).trans_le (he i))
  simpa using hh

theorem weighted_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g x y : Ω → ℝ} {a : ℝ}
    (hg : ∀ i, |g i| ≤ 1)
    (hi : Integrable (fun i => g i*x i) μ) (hj : Integrable (fun i => g i*y i) μ)
    (he : ∀ i, |x i-y i| ≤ a) :
    |(∫ i, g i*x i ∂μ) - (∫ i, g i*y i ∂μ)| ≤ a := by
  apply integral_error hi hj
  intro i
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans (he i)

/-- Applied with x the product of the p inputs at one edge, and
    g the product of their odd polynomial tilts. -/
theorem edge_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (hp : Odd p) {m u a : ℝ}
    (hm : 0 < m) (hm' : m < 1) (ha : 0 < a) (ha' : a ≤ 1/2)
    {g x : Ω → ℝ} (hg : Measurable g) (hx : Measurable x)
    (hg' : ∀ i, |g i| ≤ 1) (hx' : ∀ i, |x i| ≤ 1)
    (h₁ : (∫ i, g i * x i^1 ∂μ) = (first p m u a)^p)
    (h₃ : (∫ i, g i * x i^3 ∂μ) = (-u)^p)
    (h₅ : (∫ i, g i * x i^5 ∂μ) = 0)
    (hi : Integrable (fun i => g i * oddP m (a*x i)) μ) :
    |∫ i, g i * oddP m (a*x i) ∂μ| ≤ 2*a^7 := by
  let P := fun i => g i * edgePoly m (a*x i)
  have he : P = fun i => m*a*(g i * x i^1) + third m*a^3*(g i * x i^3)
                        + Binomial.coef m 5*a^5*(g i * x i^5) := by
    funext i
    unfold P edgePoly
    ring
  have h (n : ℕ) := term_moment (μ := μ) hg hx hg' hx' n
  have hi₁ := (h 1).const_mul (m*a)
  have hi₃ := (h 3).const_mul (third m*a^3)
  have hi₅ := (h 5).const_mul (Binomial.coef m 5*a^5)
  have hP : Integrable P μ := by rw [he]; exact (hi₁.add hi₃).add hi₅
  have hz : (∫ i, P i ∂μ) = 0 := by
    rw [he, integral_add (f := fun i => m*a*(g i*x i^1) + third m*a^3*(g i*x i^3))
      (hi₁.add hi₃) hi₅, integral_add hi₁ hi₃, integral_const_mul, integral_const_mul,
      integral_const_mul, h₁, h₃, h₅, cancel_13 hp ha hm hm', mul_zero, add_zero]
  have hh := weighted_error hg' hi (y := fun i => edgePoly m (a*x i)) hP
    (a := 2*a^7) (fun i => odd_error hm.le hm'.le
      (by rw [abs_mul,abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (hx' i)) ha')
  change |(∫ i, g i * oddP m (a*x i) ∂μ) - (∫ i, P i ∂μ)| ≤ _ at hh
  rwa [hz,sub_zero] at hh

end
end OddSpin.Twist
