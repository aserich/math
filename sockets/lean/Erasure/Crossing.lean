module
public import OnePool.PowerBound

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}

/-- After division by n, a difference of powers contracts by at most
    the upper endpoint and at least the lower endpoint. -/
theorem diff_bounds (hx : 0 ≤ x) (h : x ≤ y) (n : ℕ) :
    ((n:ℝ)+1)*x*(y^n-x^n) ≤ n*(y^(n+1)-x^(n+1)) ∧
    (n:ℝ)*(y^(n+1)-x^(n+1)) ≤ (n+1:ℝ)*y*(y^n-x^n) := by
  have hy := hx.trans h
  have hu := power_bound x y hx hy (n+1)
  have hl := power_bound y x hy hx (n+1)
  rw [Nat.cast_succ,Nat.add_sub_cancel,pow_succ,pow_succ] at hu hl
  rw [pow_succ,pow_succ]
  constructor <;> linarith

def plus (x y : ℝ) := (x+y)/(1+x*y)

def minus (x y : ℝ) := (x-y)/(1-x*y)

theorem ranges (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    0 ≤ x*y ∧ x*y ≤ x ∧ 0 ≤ minus y x ∧ minus y x ≤ y ∧
    y ≤ plus y x ∧ plus y x ≤ 1 := by
  have hy' := hx.trans h
  have hl := h.trans hy
  have hxy := mul_le_of_le_one_left hy' hl
  have hp : 0 < 1+y*x := by positivity
  refine ⟨mul_nonneg hx hy',mul_le_of_le_one_right hx hy,
    div_nonneg (by linarith) (by nlinarith),?_,?_,?_⟩
  · rcases (mul_le_of_le_one_right hy' hl).trans hy |>.eq_or_lt with he|ht
    · simpa [minus,he]
    rw [minus,div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (show y^2 ≤ 1 from pow_le_one₀ hy' hy) hx]
  · rw [plus,le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right (show y^2 ≤ 1 from pow_le_one₀ hy' hy) hx]
  · rw [plus,div_le_iff₀ hp]
    nlinarith

/-- Difference of the combined deficit and the product of the two deficits
    for the n-th power of the squared reliability. -/
def delta (x y : ℝ) (n : ℕ) :=
  ((x^2)^n-((x*y)^2)^n) + (1-y*x)/2 * ((y^2)^n-((minus y x)^2)^n)
      - (1+y*x)/2 * (((plus y x)^2)^n-(y^2)^n)


theorem negative_successor (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    (hn : 0 < n) (hd : delta x y n ≤ 0) : delta x y (n+1) ≤ 0 := by
  obtain ⟨hl,hu,hm,hM,hp,_⟩ := ranges hx h hy
  have hy' := hx.trans h
  have h₀ := pow_le_pow_left₀ hl hu 2
  have h₁ := pow_le_pow_left₀ hm hM 2
  have h₂ := pow_le_pow_left₀ hy' hp 2
  have h₃ := (diff_bounds (sq_nonneg _) h₀ n).2
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) (by positivity : 0 ≤ (n:ℝ)+1))
      (sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg _) h₀ n))
  have h₅ := mul_le_mul_of_nonneg_left (diff_bounds (sq_nonneg _) h₁ n).2
    (show 0 ≤ (1-y*x)/2 by nlinarith)
  have h₆ := mul_le_mul_of_nonneg_left (diff_bounds (sq_nonneg _) h₂ n).1
    (show 0 ≤ (1+y*x)/2 by positivity)
  have h₇ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ((n:ℝ)+1)*y^2 by positivity) hd
  apply nonpos_of_mul_nonpos_right _ (show (0:ℝ) < n by positivity)
  unfold delta at *
  linarith only [h₃.trans h₄,h₅,h₆,h₇]

end
end OnePool.Erasure
