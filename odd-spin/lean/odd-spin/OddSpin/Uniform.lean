module

public import OddSpin.SiteEstimate

@[expose] public section

open MeasureTheory
namespace OddSpin.Twist

noncomputable section

/-!
Uniform constants when the one-step exponent varies in [1/2,M], M<1.
-/

def common (p : ℕ) (u M : ℝ) :=
  (1/4:ℝ) * (u * (((1-M)/6) ^ ((p:ℝ)⁻¹)))^(2*(p-1))

theorem common_pos {u M : ℝ} (hu : 0 < u) (hM : M < 1) (p : ℕ) : 0 < common p u M := by
  have hh : 0 < 1-M := by linarith
  unfold common
  positivity

theorem common_le {u m M : ℝ} (hu : 0 < u) (hm : 1/2 ≤ m)
    (hmM : m ≤ M) (hM : M < 1) (p : ℕ) :
    common p u M ≤ mainConstant p m u := by
  have hm0 : 0 < m := by linarith
  have h₀ : 0 < 1-M := by linarith
  have h₁ : (1-M)/6 ≤ third m / m := by
    rw [le_div_iff₀ hm0,third]
    have h : 1-M ≤ (m-1)*(m-2) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h hm0.le]
  have h₂ : (1/4:ℝ) ≤ m^2 := by nlinarith
  unfold common mainConstant scale
  gcongr

/-- The good event may contain a further independent average over z.
    A common orientation means the product of the two coupling signs
    has already been factored out. -/
theorem signed_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {a m u M : ℝ} {p : ℕ}
    (hu : 0 < u) (hm : 1/2 ≤ m) (hmM : m ≤ M) (hM : M < 1)
    (ha : 0 < a) (hi : Integrable f μ)
    (hf : ∀ i, mainConstant p m u * a^((6:ℝ)-4/p) - 1546*a^((6:ℝ)-2/p) ≤ f i) :
    common p u M * a^((6:ℝ)-4/p) - 1546*a^((6:ℝ)-2/p) ≤ ∫ i, f i ∂μ := by
  have hh := integral_mono (integrable_const _) hi hf
  simp only [integral_const,probReal_univ,one_smul] at hh
  refine le_trans ?_ hh
  exact sub_le_sub (mul_le_mul_of_nonneg_right (common_le hu hm hmM hM p)
    (by positivity)) (le_refl _)

theorem uniform_threshold {p : ℕ} (hp : 1 ≤ p) {u M δ : ℝ}
    (hu : 0 < u) (hM : M < 1) (hδ : 0 < δ) (b : ℝ) :
    ∃ a₀ > (0:ℝ), ∀ a ∈ Set.Ioo (0:ℝ) a₀, a ≤ 1/8 ∧
    2*1546*a^((2:ℝ)/p) ≤ common p u M ∧
    32*b^2*((p:ℝ)-1)*a^((8:ℝ)/p) < δ*((common p u M)^2/128) :=
  threshold hp (common_pos hu hM p) hδ b 1546

theorem common_lower {p : ℕ} {a K k x : ℝ} (ha : 0 < a)
    (hs : 2*K * a^((2:ℝ)/p) ≤ k)
    (hl : k * a^((6:ℝ)-4/p) - K * a^((6:ℝ)-2/p) ≤ x) :
    k/2 * a^((6:ℝ)-4/p) ≤ x := by
  have h := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg ha.le ((6:ℝ)-4/p))
  have he : a^((6:ℝ)-2/p) = a^((2:ℝ)/p) * a^((6:ℝ)-4/p) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  rw [he] at hl
  linarith

/-- Uniform in m and the background. The bivariate signed projection
    averaged with either orientation yields the required four-sign loss. -/
theorem common_loss {p : ℕ} (hp : 1 ≤ p) {a k A B C D : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k)
    (hs : 2*1546 * a^((2:ℝ)/p) ≤ k)
    (hl : k * a^((6:ℝ)-4/p) - 1546 * a^((6:ℝ)-2/p) ≤ |cross A B C D|)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hu : A+B+C+D ≤ 16) :
    k^2 / 128 * a^((12:ℝ)-8/p) ≤ fourGap A B C D :=
  site_lower hp ha hA hB hC hD hu hk (common_lower ha hs hl)

end
end OddSpin.Twist
