module

public import OddSpin.Moments

@[expose] public section

open MeasureTheory
namespace OddSpin.Twist

noncomputable section

/-!
Explicit uniform bounds on the signed two-clause interaction after
integration. The old background mean z is arbitrary. The sign of
the two original couplings can be absorbed in one group by symmetry.
-/

theorem scale_bound {m : ℝ} (hm : 0 < m) (hm' : m < 1) (p : ℕ) :
    0 < scale p m ∧ scale p m ≤ 1 := by
  have hh := div_pos (third_pos hm hm') hm
  have ht : third m / m ≤ 1 := by
    rw [div_le_iff₀ hm,one_mul,third]
    have h : (m-1)*(m-2) ≤ 6 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h hm.le]
  exact ⟨Real.rpow_pos_of_pos hh _,Real.rpow_le_one hh.le ht (by positivity)⟩

theorem quartic_scale {p : ℕ} (hp : 1 ≤ p) {m u a : ℝ} (hm : 0 < m) (hm' : m < 1)
    (hu : 0 < u) (hu' : u ≤ 1) (ha : 0 < a) :
    a^4 * |first p m u a * (-u)|^(p-1) ≤ a^((6:ℝ)-2/p) := by
  have h := scale_bound hm hm' p
  have hf : 0 < first p m u a :=
    mul_pos (mul_pos hu h.1) (Real.rpow_pos_of_pos ha _)
  have hc : u * scale p m * u ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg hu.le h.1.le) hu').trans
      ((mul_le_of_le_one_right hu.le h.2).trans hu')
  have hf' : |first p m u a * (-u)| ≤ a^((2:ℝ)/p) := by
    rw [abs_mul,abs_neg,abs_of_pos hf,abs_of_pos hu,first,mul_right_comm (u*scale p m)]
    exact mul_le_of_le_one_left (by positivity) hc
  calc
    _ ≤ a^4 * (a^((2:ℝ)/p))^(p-1) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast a 4, ← Real.rpow_add ha]
      congr 1
      rw [Nat.cast_sub hp,Nat.cast_one]
      have hp0 : (p:ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

theorem sixth_scale {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a^6 ≤ a^((6:ℝ)-2/p) := by
  rw [← Real.rpow_natCast a 6]
  apply Real.rpow_le_rpow_of_exponent_ge ha ha'
  push_cast
  exact sub_le_self _ (by positivity)

def mainConstant (p : ℕ) (m u : ℝ) :=
  m^2 * (u * scale p m)^(2*(p-1))

theorem main_pos {m u : ℝ} (hm : 0 < m) (hm' : m < 1) (hu : 0 < u) (p : ℕ) :
    0 < mainConstant p m u := by
  have h := (scale_bound hm hm' p).1
  unfold mainConstant
  positivity

theorem main_scale {p : ℕ} (hp : 1 ≤ p) {m u a z : ℝ} (hm : 0 < m) (hm' : m < 1)
    (hz : |z| ≤ 1) (ha : 0 < a) :
    mainConstant p m u * a^((6:ℝ)-4/p) ≤ quadratic m z * (a^2 * first p m u a^(2*(p-1))) := by
  rw [mainConstant, mul_assoc, ← mixed_scale hp ha]
  exact mul_le_mul_of_nonneg_right (mixed_coeff hm.le hm'.le hz)
    (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul _) _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The good-root moment identities are the integrals of g·x·y and
    g·(x³y+xy³). Their product structure is obtained from group_moment. -/
theorem signed_site {p : ℕ} (hp : 1 ≤ p) {m u a z : ℝ}
    (hm : 0 < m) (hm' : m < 1) (hu : 0 < u) (hu' : u ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1/8) (hz : |z| ≤ 1)
    {g x y : Ω → ℝ} (hg : ∀ i, |g i| ≤ 1) (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ a)
    (hi : Integrable (fun i => g i * projected m z (x i) (y i)) μ)
    (h₂ : Integrable (fun i => g i * (x i*y i)) μ)
    (h₄ : Integrable (fun i => g i * (x i^3*y i + x i*y i^3)) μ)
    (he₂ : (∫ i, g i * (x i*y i) ∂μ) = a^2 * first p m u a^(2*(p-1)))
    (he₄ : (∫ i, g i * (x i^3*y i + x i*y i^3) ∂μ) =
      2*a^4 * (first p m u a*(-u))^(p-1)) :
    mainConstant p m u * a^((6:ℝ)-4/p) - 1546*a^((6:ℝ)-2/p) ≤
      ∫ i, g i * projected m z (x i) (y i) ∂μ := by
  have he : (fun i => g i * lowPoly m z (x i) (y i)) = fun i =>
      quadratic m z * (g i * (x i*y i)) +
      quartic m z * (g i * (x i^3*y i + x i*y i^3)) := by
    funext i
    unfold lowPoly
    ring
  have hl : Integrable (fun i => g i * lowPoly m z (x i) (y i)) μ := by
    rw [he]
    exact (h₂.const_mul _).add (h₄.const_mul _)
  have hE := weighted_error hg hi hl (fun i => projected_bound hm.le hm'.le hz (hx i) (hy i) ha')
  rw [he, integral_add (h₂.const_mul _) (h₄.const_mul _),integral_const_mul,
    integral_const_mul,he₂,he₄] at hE
  have hq : |quartic m z * (2*a^4*(first p m u a*(-u))^(p-1))| ≤ 14*a^((6:ℝ)-2/p) := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*a^4),abs_pow]
    have hq' := quartic_bound hm.le hm'.le hz
    have hc := quartic_scale hp hm hm' hu hu' ha
    calc
      _ ≤ 7 * (2*a^4*|first p m u a*(-u)|^(p-1)) := by gcongr
      _ ≤ _ := by linarith
  linarith [(abs_le.mp hE).1,(abs_le.mp hq).1, main_scale (u := u) hp hm hm' hz ha,
    sixth_scale hp ha (by linarith)]

end
end OddSpin.Twist
