module
public import Erasure.Crossing

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}

theorem phi_view (x : ℝ) : divFair x = (xl (1+x) + xl (1-x))/2 := by
  unfold divFair phi xl
  ring

theorem join_plus (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (1+x*y)/2 * divFair (plus x y) =
      (xl ((1+x)*(1+y)) + xl ((1-x)*(1-y)) - 2*xl (1+x*y))/4 := by
  have hp := mul_nonneg (show 0 ≤ 1+x by linarith [(abs_le.mp hx).1])
    (show 0 ≤ 1+y by linarith [(abs_le.mp hy).1])
  have hm := mul_nonneg (show 0 ≤ 1-x by linarith [(abs_le.mp hx).2])
    (show 0 ≤ 1-y by linarith [(abs_le.mp hy).2])
  have he : (1+x*y)*plus x y = x+y := by
    by_cases h : 1+x*y = 0
    · rw [h,zero_mul]; linarith
    exact mul_div_cancel₀ _ h
  have ha := xl_mul (1+x*y) (1+plus x y)
  have hb := xl_mul (1+x*y) (1-plus x y)
  rw [show (1+x*y)*(1+plus x y) = (1+x)*(1+y) by rw [mul_add,mul_one,he];ring] at ha
  rw [show (1+x*y)*(1-plus x y) = (1-x)*(1-y) by rw [mul_sub,mul_one,he];ring] at hb
  rw [phi_view]
  linarith

theorem balance (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (1+x*y)/2 * divFair (plus x y) + (1-x*y)/2 * divFair (minus x y) =
      divFair x + divFair y - divFair (x*y) := by
  have he := join_plus hx (show |-y| ≤ 1 by simpa)
  simpa only [plus,minus,← sub_eq_add_neg,mul_neg,sub_neg_eq_add] using
    (show (1+x*y)/2 * divFair (plus x y) + (1+x*(-y))/2 * divFair (plus x (-y)) =
      divFair x + divFair y - divFair (x*y) by
        rw [join_plus hx hy,he,phi_view,phi_view,phi_view]
        simp only [mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
        rw [xl_mul (1+x) (1+y),xl_mul (1-x) (1-y),xl_mul (1+x) (1-y),
            xl_mul (1-x) (1+y)]
        ring)


end
end OnePool.Erasure
