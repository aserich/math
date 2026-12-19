module

public import OddSpin.SignGap
public import OddSpin.Binomial

@[expose] public section

open Filter Topology
open OddSpin.Binomial
namespace OddSpin.Twist

noncomputable section

theorem coef_three (m : ℝ) : coef m 3 = third m := by
  norm_num [coef,falling,third,Nat.factorial]

/-- A uniform real binomial remainder, valid on both signs of the argument. -/
theorem taylor {q x a : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : |x| ≤ a) (ha : a ≤ 1/2)
    (k : ℕ) :
    |(1+x)^q - ∑ n ∈ Finset.range k, coef q n * x^n| ≤ 2*a^k := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans hx
  have ha1 : a < 1 := by linarith
  have ht := Binomial.hasSum q (hx.trans_lt ha1)
  have hh : HasSum (fun n => coef q (n+k) * x^(n+k))
      ((1+x)^q - ∑ n ∈ Finset.range k, coef q n * x^n) := by
    rw [hasSum_nat_add_iff (f := fun n => coef q n * x^n) k, sub_add_cancel]
    exact ht
  have hm (n : ℕ) : ‖coef q (n+k) * x^(n+k)‖ ≤ a^n*a^k := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,← pow_add]
    exact (mul_le_of_le_one_left (by positivity) (coef_le hq hq' _)).trans
      (pow_le_pow_left₀ (abs_nonneg x) hx _)
  have hs := (summable_geometric_of_lt_one ha0 ha1).mul_right (a^k)
  rw [← hh.tsum_eq, ← Real.norm_eq_abs]
  calc
    _ ≤ _ := norm_tsum_le_tsum_norm hh.summable.norm
    _ ≤ ∑' n : ℕ, a^n*a^k := hh.summable.norm.tsum_le_tsum hm hs
    _ = (1-a)⁻¹ * a^k := by rw [tsum_mul_right, tsum_geometric_of_lt_one ha0 ha1]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith

def oddP (m x : ℝ) := ((1+x)^m - (1-x)^m)/2

def edgePoly (m x : ℝ) := m*x + third m*x^3 + coef m 5*x^5

theorem poly_odd (m x : ℝ) :
    ((∑ n ∈ Finset.range 7, coef m n * x^n) -
      (∑ n ∈ Finset.range 7, coef m n * (-x)^n))/2 = edgePoly m x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coef_one, coef_three, edgePoly]
  ring

theorem odd_error {m x a : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hx : |x| ≤ a) (ha : a ≤ 1/2) :
    |oddP m x - edgePoly m x| ≤ 2*a^7 := by
  have h₁ := abs_le.mp (taylor hm hm' hx ha 7)
  have h₂ := abs_le.mp (taylor hm hm' (x := -x) (by rwa [abs_neg]) ha 7)
  rw [← sub_eq_add_neg] at h₂
  rw [oddP, ← poly_odd, abs_le]
  constructor <;> linarith

end
end OddSpin.Twist
