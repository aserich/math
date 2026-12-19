module

public import OddSpin.Negative

@[expose] public section
open Real

namespace OddSpin.Regular
noncomputable section

set_option maxHeartbeats 1600000

theorem child_0 : 0 < children 1 1 0 ∧ children 1 1 0 < 1222 := by
  have c61 := sqrt_61
  have c11 := sqrt_11
  have c341 := sqrt_341
  have c91 := sqrt_91
  have c1921 := sqrt_1921
  have c671 := sqrt_671
  have c10901 := sqrt_10901
  have c4651 := sqrt_4651
  have c62281 := sqrt_62281
  norm_num [children,arm,a] at *
  constructor <;> linarith only [c61, c11, c341, c91, c1921, c671, c10901, c4651, c62281]

theorem child_1 : 286/100 < children 1 1 1 := by
  have c61 := sqrt_61
  have c11 := sqrt_11
  have c341 := sqrt_341
  have c91 := sqrt_91
  have c1921 := sqrt_1921
  have c671 := sqrt_671
  have c10901 := sqrt_10901
  have c4651 := sqrt_4651
  have c62281 := sqrt_62281
  norm_num [children,arm,a] at *
  linarith only [c61, c11, c341, c91, c1921, c671, c10901, c4651, c62281]

theorem child_3 : children 1 1 3 < -126/1000 := by
  have c61 := sqrt_61
  have c11 := sqrt_11
  have c341 := sqrt_341
  have c91 := sqrt_91
  have c1921 := sqrt_1921
  have c671 := sqrt_671
  have c10901 := sqrt_10901
  have c4651 := sqrt_4651
  have c62281 := sqrt_62281
  norm_num [children,arm,a] at *
  linarith only [c61, c11, c341, c91, c1921, c671, c10901, c4651, c62281]

theorem reverse_moment (e d : ℝ) (k : ℕ) :
    tiltedMoment (-e) (-d) k = (-1:ℝ)^k * tiltedMoment e d k := by
  have aux (n : ℕ) : children (-e) (-d) n = (-1:ℝ)^n * children e d n := by
    have reduce (u v : ℝ) :
        √(1+(-e*u)*(-d*v)) * (((-e*u)+(-d*v))/(1+(-e*u)*(-d*v)))^n =
        (-1:ℝ)^n * (√(1+(e*u)*(d*v)) * (((e*u)+(d*v))/(1+(e*u)*(d*v)))^n) := by
      simp only [neg_mul, ← neg_add, neg_div]
      rw [neg_pow]
      ring_nf
    simp only [children,arm,reduce]
    ring
  rw [tiltedMoment, tiltedMoment, aux, aux 0, pow_zero, one_mul, mul_div_assoc]

theorem exchange_moment (e d : ℝ) (k : ℕ) :
    tiltedMoment e d k = tiltedMoment d e k := by
  have aux (n : ℕ) : children e d n = children d e n := by
    simp only [children,arm]
    ring_nf
  rw [tiltedMoment, tiltedMoment, aux, aux 0]

theorem opposite_zero (k : ℕ) (h : Odd k) : tiltedMoment 1 (-1) k = 0 := by
  have r := reverse_moment 1 (-1) k
  rw [neg_neg, h.neg_pow,one_pow,neg_one_mul,exchange_moment] at r
  linarith

theorem negative_output : output < -1/10000000 := by
  have b := child_0
  have e : output = (children 1 1 1 * children 1 1 3) / (2 * children 1 1 0^2) := by
    unfold output split
    rw [reverse_moment 1 1 1,reverse_moment 1 1 3,exchange_moment (-1) 1 1,
      opposite_zero 1 (by decide),opposite_zero 3 (by decide)]
    unfold tiltedMoment
    ring
  rw [e, div_lt_iff₀ (by nlinarith : 0 < 2 * children 1 1 0^2)]
  have l := child_1
  have r := child_3
  nlinarith [mul_lt_mul_of_pos_left r (by linarith : 0 < children 1 1 1)]

end
end OddSpin.Regular
