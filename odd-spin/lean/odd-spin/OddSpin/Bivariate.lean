module

public import OddSpin.Remainder

@[expose] public section

open Filter Topology
open OddSpin.Binomial
namespace OddSpin.Twist

noncomputable section

/-!
Explicit odd-odd projection of the two-clause star. The error bound is
uniform over the background magnetization and over 0 ≤ m ≤ 1.
-/

def perturb (z x y : ℝ) := z*(x+y)+x*y

def projected (m z x y : ℝ) :=
  cross ((1+perturb z x y)^m) ((1+perturb z x (-y))^m)
    ((1+perturb z (-x) y)^m) ((1+perturb z (-x) (-y))^m)

def poly (m t : ℝ) := ∑ n ∈ Finset.range 6, coef m n * t^n

def projectedPoly (m z x y : ℝ) :=
  cross (poly m (perturb z x y)) (poly m (perturb z x (-y)))
    (poly m (perturb z (-x) y)) (poly m (perturb z (-x) (-y)))

def quadratic (m z : ℝ) := m*(1+(m-1)*z^2)
def quartic (m z : ℝ) := 3*coef m 3*z^2 + 4*coef m 4*z^4

def lowPoly (m z x y : ℝ) :=
  quadratic m z * (x*y) + quartic m z * (x^3*y+x*y^3)

def highPoly (m z x y : ℝ) :=
  1*coef m 3*z^0*x^3*y^3 +
  12*coef m 4*z^2*x^3*y^3 +
  30*coef m 5*z^4*x^3*y^3 +
  5*coef m 5*z^4*x^5*y^1 +
  5*coef m 5*z^4*x^1*y^5 +
  10*coef m 5*z^2*x^3*y^5 +
  10*coef m 5*z^2*x^5*y^3 +
  1*coef m 5*z^0*x^5*y^5

theorem coef_two (m : ℝ) : coef m 2 = m*(m-1)/2 := by
  norm_num [coef,falling,Nat.factorial]

set_option maxHeartbeats 1500000 in
theorem projected_poly (m z x y : ℝ) :
    projectedPoly m z x y = lowPoly m z x y + highPoly m z x y := by
  simp only [projectedPoly,poly,cross,perturb,Finset.sum_range_succ, Finset.sum_range_zero,
    coef_zero,coef_one,coef_two,lowPoly,highPoly,quadratic,quartic]
  ring

theorem perturb_bound {z x y a : ℝ} (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a)
    (ha : a ≤ 1) : |perturb z x y| ≤ 3*a := by
  have ha0 := (abs_nonneg _).trans hx
  unfold perturb
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_of_le_one_left (abs_nonneg (x+y)) hz
  have h₂ : |x| * |y| ≤ a*a := mul_le_mul hx hy (abs_nonneg _) ha0
  nlinarith [abs_add_le x y]

theorem four_error {A B C D a b c d t : ℝ} (h₁ : |A-a| ≤ t) (h₂ : |B-b| ≤ t)
    (h₃ : |C-c| ≤ t) (h₄ : |D-d| ≤ t) : |cross A B C D - cross a b c d| ≤ t := by
  unfold cross
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄]

theorem projected_taylor {z x y a m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a) (ha : a ≤ 1/8) :
    |projected m z x y - projectedPoly m z x y| ≤ 2*(3*a)^6 := by
  have hxx : |-x| ≤ a := by rwa [abs_neg]
  have hyy : |-y| ≤ a := by rwa [abs_neg]
  have aux {u v : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ a) :=
    taylor hm hm' (perturb_bound hz hu hv (by linarith)) (by linarith) 6
  exact four_error (aux hx hy) (aux hx hyy) (aux hxx hy) (aux hxx hyy)

theorem term_bound {a z x y m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a) (ha : a ≤ 1)
    (b : ℝ) (hb : 0 ≤ b) (n k i j : ℕ) (hij : 6 ≤ i+j) :
    |b*coef m n*z^k*x^i*y^j| ≤ b*a^6 := by
  have ha0 := (abs_nonneg _).trans hx
  simp only [abs_mul, abs_pow, abs_of_nonneg hb]
  calc
    _ ≤ b*1*1^k*a^i*a^j := by
      have hh := coef_le hm hm' n
      gcongr
    _ = b*a^(i+j) := by rw [pow_add,one_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0 ha hij) hb

theorem high_bound {z x y a m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a) (ha : a ≤ 1) :
    |highPoly m z x y| ≤ 74*a^6 := by
  have h := term_bound hm hm' hz hx hy ha
  have add {a b c d : ℝ} (h₁ : |a| ≤ c) (h₂ : |b| ≤ d) : |a+b| ≤ c+d :=
    (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have he := add (add (add (add (add (add (add
    (h 1 (by norm_num) 3 0 3 3 (by decide)) (h 12 (by norm_num) 4 2 3 3 (by decide)))
    (h 30 (by norm_num) 5 4 3 3 (by decide))) (h 5 (by norm_num) 5 4 5 1 (by decide)))
    (h 5 (by norm_num) 5 4 1 5 (by decide))) (h 10 (by norm_num) 5 2 3 5 (by decide)))
    (h 10 (by norm_num) 5 2 5 3 (by decide))) (h 1 (by norm_num) 5 0 5 5 (by decide))
  exact he.trans (by linarith)

theorem quartic_bound {z m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hz : |z| ≤ 1) : |quartic m z| ≤ 7 := by
  unfold quartic
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_pow]
  have h₁ := coef_le hm hm' 3
  have h₂ := coef_le hm hm' 4
  calc
    _ ≤ |(3:ℝ)| * 1*1^2 + |(4:ℝ)| * 1*1^4 := by gcongr
    _ = _ := by norm_num

theorem projected_bound {z x y a m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a) (ha : a ≤ 1/8) :
    |projected m z x y - lowPoly m z x y| ≤ 1532*a^6 := by
  have ht := projected_taylor hm hm' hz hx hy ha
  rw [projected_poly] at ht
  have hh := high_bound hm hm' hz hx hy (by linarith)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ht,abs_le.mp hh]

end
end OddSpin.Twist
