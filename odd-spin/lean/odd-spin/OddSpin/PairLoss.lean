module

public import OddSpin.PairPower

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-! The uniform leading coefficient on the entire compact m-interval. -/

variable {a m u η z κ : ℝ} {p : ℕ}

def lead (p : ℕ) (η u : ℝ) :=
  η^2 * (u * ((η/6) ^ ((p:ℝ)⁻¹)))^(2*(p-1))

lemma lead_pos (hη : 0 < η) (hu : 0 < u) (p : ℕ) : 0 < lead p η u := by
  unfold lead
  positivity

lemma lead_le (hη : 0 < η) (hu : 0 < u) (hm : η ≤ m)
    (hm' : m ≤ 1-η) (p : ℕ) : lead p η u ≤ mainConstant p m u := by
  have h₀ := hη.trans_le hm
  have ht : η/6 ≤ third m / m := by
    rw [le_div_iff₀ h₀,third]
    have : η ≤ (m-1)*(m-2) := by nlinarith [sq_nonneg (1-m)]
    linarith [mul_le_mul_of_nonneg_right this h₀.le]
  unfold lead mainConstant scale
  gcongr

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)

lemma pairMoment (i j : Ω) (k l : ℕ) :
    (∫ s, t.bias i s.1 * t.bias j s.2 * (X.spin i s.1 ^ k * X.spin j s.2 ^ l)
      ∂X.inner.prod X.inner) = oddMom X t k i * oddMom X t l j := by
  unfold oddMom
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with s
  ring

lemma pairMoment_int (i j : Ω) (k l : ℕ) :
    Integrable (fun s : S × S => t.bias i s.1 * t.bias j s.2 *
      (X.spin i s.1 ^ k * X.spin j s.2 ^ l)) (X.inner.prod X.inner) := by
  refine int_bdd (by fun_prop) (C := 1) fun s => ?_
  apply sign_bias (sign_bias (t.bound _ _) (t.bound _ _))
  rw [abs_mul, abs_pow, abs_pow]
  exact (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (abs_nonneg _) (X.bound _ _))).trans (pow_le_one₀ (abs_nonneg _) (X.bound _ _))

lemma quadratic_moment (i j : Ω) (a : ℝ) :
    (∫ s, t.bias i s.1 * t.bias j s.2 * (a*X.spin i s.1 * (a*X.spin j s.2))
      ∂X.inner.prod X.inner) = a^2 * (oddMom X t 1 i * oddMom X t 1 j) := by
  rw [← pairMoment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  ring

lemma quartic_moment (i j : Ω) (a : ℝ) :
    (∫ s, t.bias i s.1 * t.bias j s.2 * ((a*X.spin i s.1)^3*(a*X.spin j s.2) +
      a*X.spin i s.1*(a*X.spin j s.2)^3) ∂X.inner.prod X.inner) =
      a^4 * (oddMom X t 3 i * oddMom X t 1 j + oddMom X t 1 i * oddMom X t 3 j) := by
  rw [← pairMoment, ← pairMoment,
    ← integral_add (pairMoment_int X t i j 3 1) (pairMoment_int X t i j 1 3),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  ring

def coeffPair (a m z : ℝ) (i j : Ω) :=
  cross (pairPower X t a m 1 1 i j z) (pairPower X t a m 1 (-1) i j z)
    (pairPower X t a m (-1) 1 i j z) (pairPower X t a m (-1) (-1) i j z)

lemma pair_term (hp : 1 ≤ p) (h : Small a m) (hz : |z| ≤ 1) (hu : 0 < u)
    (hu' : u ≤ 1) (i j : Ω)
    (hi : oddMom X t 1 i = first p m u a ^ (p-1))
    (hj : oddMom X t 1 j = first p m u a ^ (p-1))
    (hi' : oddMom X t 3 i = (-u)^(p-1))
    (hj' : oddMom X t 3 j = (-u)^(p-1)) :
    mainConstant p m u * a^((6:ℝ)-4/p) - 1546*a^((6:ℝ)-2/p) ≤ coeffPair X t a m z i j := by
  unfold coeffPair
  rw [pairPower_cross X t h hz]
  apply signed_site hp h.interior h.below hu hu' h.pos h.small hz
    (g := fun s : S × S => t.bias i s.1 * t.bias j s.2)
    (x := fun s => a*X.spin i s.1) (y := fun s => a*X.spin j s.2)
    (fun _ => sign_bias (t.bound _ _) (t.bound _ _))
    (fun _ => h.scaled (X.bound _ _)) (fun _ => h.scaled (X.bound _ _))
    (projected_int X t h hz i j)
  · refine int_bdd (by fun_prop) (C := 1) fun s => ?_
    exact sign_bias (sign_bias (t.bound _ _) (t.bound _ _))
      (sign_bias ((h.scaled (X.bound _ _)).trans h.le_one)
        ((h.scaled (X.bound _ _)).trans h.le_one))
  · refine int_bdd (by fun_prop) (C := 2) fun s => ?_
    have h₁ := (h.scaled (X.bound i s.1)).trans h.le_one
    have h₂ := (h.scaled (X.bound j s.2)).trans h.le_one
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (sign_bias (t.bound _ _) (t.bound _ _))).trans
    apply (abs_add_le _ _).trans
    have h₃ : |(a*X.spin i s.1)^3| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h₁
    have h₄ : |(a*X.spin j s.2)^3| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h₂
    linarith [sign_bias h₃ h₂, sign_bias h₁ h₄]
  · rw [quadratic_moment,hi,hj,← pow_add, two_mul (p-1)]
  · rw [quartic_moment,hi,hj,hi',hj',mul_pow]
    ring

def sizePair (p : ℕ) (η u a : ℝ) := lead p η u / 2 * a^((6:ℝ)-4/p)

theorem pair_gain (hp : 1 ≤ p) (h : Small a m) (hz : |z| ≤ 1) (hu : 0 < u)
    (hu' : u ≤ 1) (hη : 0 < η) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (hsmall : 2*1546 * a^((2:ℝ)/p) ≤ lead p η u)
    (ht : Targeted X t κ (target p m u a))
    {i j : Fin (p-1) → Ω} (hi : i ∈ allGood X κ (p-1)) (hj : j ∈ allGood X κ (p-1)) :
    sizePair p η u a ≤ coeffPair (group X (p-1)) (grouped t (p-1)) a m z i j := by
  apply common_lower h.pos hsmall
  refine le_trans (sub_le_sub ?_ (le_refl _)) (pair_term _ _ hp h hz hu hu' i j
    (grouped_moment X t ht hi 0) (grouped_moment X t ht hj 0)
    (grouped_moment X t ht hi 1) (grouped_moment X t ht hj 1))
  exact mul_le_mul_of_nonneg_right (lead_le hη hu hm hm' p) (Real.rpow_nonneg h.pos.le _)

end
end OddSpin.OneStep
