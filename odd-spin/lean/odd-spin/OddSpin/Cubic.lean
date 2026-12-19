module

public import OddSpin.Uniform

@[expose] public section

open MeasureTheory
namespace OddSpin.Twist

noncomputable section

/-!
Explicit last inequalities for the cubic witness. Exponent and objective
bounds are conditional on the specified one-step input. This file does
not certify the numerical quadrature used to locate the reference point.
-/

theorem cubic_scale {m : ℝ} (hm : 1/2 ≤ m)
    (hm' : m ≤ 1 - 5/(10:ℝ)^8) :
    1/(10:ℝ)^3 ≤ scale 3 m := by
  have hm0 : 0 < m := by linarith
  have hm1 : m < 1 := by linarith
  have hh : (1/(10:ℝ)^3)^3 ≤ third m/m := by
    rw [le_div_iff₀ hm0,third]
    have h : (m-1)*(m-2) ≥ 5/(10:ℝ)^8 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h hm0.le]
  have ht := Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ ((3:ℕ):ℝ)⁻¹)
  unfold scale
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by decide : (3:ℕ) ≠ 0)] at ht

theorem cubic_constant {m : ℝ} (hm : 1/2 ≤ m)
    (hm' : m ≤ 1 - 5/(10:ℝ)^8) :
    1/(10:ℝ)^93 ≤ mainConstant 3 m (1/(10:ℝ)^20) := by
  have hs := cubic_scale hm hm'
  have hu : (1/2:ℝ)^2 ≤ m^2 := by gcongr
  unfold mainConstant
  calc
    _ ≤ (1/2:ℝ)^2 * ((1/(10:ℝ)^20)*(1/(10:ℝ)^3))^(2*(3-1:ℕ)) := by norm_num
    _ ≤ _ := by gcongr

theorem relax {a : ℝ} (hc : a ≤ 1/(10:ℝ)^1024) : a ≤ 1/(10:ℝ)^200 := by
  apply hc.trans
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))

theorem cubic_small {a : ℝ} (ha : 0 < a) (hc : a ≤ 1/(10:ℝ)^1024) :
    2*1546 * a^((2:ℝ)/(3:ℕ)) ≤ 1/(10:ℝ)^93 := by
  have ha1 : a ≤ 1 := by exact (relax hc).trans (by norm_num)
  have hc' : a ≤ (1/(10:ℝ)^100)^2 := (relax hc).trans (by norm_num)
  have hl : a^((2:ℝ)/(3:ℕ)) ≤ a^((2:ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_ge ha ha1 (by norm_num)
  have h₁ := Real.rpow_le_rpow ha.le hc' (by norm_num : (0:ℝ) ≤ ((2:ℕ):ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide : (2:ℕ) ≠ 0)] at h₁
  simp only [Nat.cast_ofNat] at h₁
  exact (mul_le_mul_of_nonneg_left (hl.trans h₁) (by norm_num : (0:ℝ) ≤ 2*1546)).trans
    (by norm_num)

theorem cubic_site {a A B C D : ℝ} (ha : 0 < a) (hc : a ≤ 1/(10:ℝ)^1024)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hu : A+B+C+D ≤ 16)
    (hl : (1/(10:ℝ)^93)*a^((14:ℝ)/3) - 1546*a^((16:ℝ)/3) ≤ |cross A B C D|) :
    2/(10:ℝ)^190 * a^((28:ℝ)/3) ≤ fourGap A B C D := by
  have he := common_loss (p := 3) (by decide) ha (by positivity) (cubic_small ha hc)
    (A := A) (B := B) (C := C) (D := D) (by norm_num at hl ⊢; exact hl) hA hB hC hD hu
  simp only [Nat.cast_ofNat] at he
  rw [show (12:ℝ)-8/3 = 28/3 by norm_num] at he
  exact (mul_le_mul_of_nonneg_right (by norm_num :
    (2:ℝ)/10^190 ≤ (1/(10:ℝ)^93)^2/128) (show 0 ≤ a^((28:ℝ)/3) by positivity)).trans he

/-- Conditional quantitative separation at the actual cubic parameters.
    S and S' are the two star values, H and H' the normalized edge costs. -/
theorem cubic_separation {a S S' H H' : ℝ}
    (ha : 0 < a) (hc : a ≤ 1/(10:ℝ)^1024)
    (he : H'-H ≤ 32*a^14)
    (hs : 1/(10:ℝ)^190 * a^((28:ℝ)/3) ≤ S-S') :
    S' + (1.085544^2/a^2)*2*H' + 1/(10:ℝ)^191 * a^((28:ℝ)/3) ≤
      S + (1.085544^2/a^2)*2*H := by
  have hcost : (1.085544^2/a^2)*2*(H'-H) ≤ 100*a^12 := by
    calc
      _ ≤ (1.085544^2/a^2)*2*(32*a^14) := by gcongr
      _ = (1.085544^2*64)*a^12 := by field_simp; norm_num
      _ ≤ _ := by gcongr; norm_num
  have h₁ : a^((8:ℝ)/3) ≤ a := by
    have hu := Real.rpow_le_rpow_of_exponent_ge ha ((relax hc).trans (by norm_num))
      (show (1:ℝ) ≤ 8/3 by norm_num)
    rwa [Real.rpow_one] at hu
  have h₂ : (100:ℝ)*a^((8:ℝ)/3) < 9/(10:ℝ)^191 :=
    (mul_le_mul_of_nonneg_left (h₁.trans (relax hc)) (by norm_num : (0:ℝ) ≤ 100)).trans_lt (by norm_num)
  have h := powers_separate (p := 3) ha (E := 100) (s := 9/(10:ℝ)^191) (by simpa using h₂)
  rw [show (12:ℝ)-8/(3:ℕ) = 28/3 by norm_num] at h
  linarith only [hcost,hs,h]

end
end OddSpin.Twist
