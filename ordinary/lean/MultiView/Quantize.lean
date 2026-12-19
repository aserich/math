module

public import MultiView.Bounds

@[expose] public section

/-! Uniform scalar precision for observations and covariance entries. -/

namespace MultiView.Many.Finite
open Finset
noncomputable section

def clipped (m : ℕ) (x : ℝ) := max (-(m:ℝ)) (min (m:ℝ) x)

def code (m N : ℕ) (x : ℝ) : ℤ := ⌊(N:ℝ) * clipped m x⌋

def q (m N : ℕ) (x : ℝ) := (code m N x:ℝ) / N

variable {m N : ℕ}

theorem grid_error (m : ℕ) (h : 0 < N) (x : ℝ) :
    |q m N x - clipped m x| ≤ 1/(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by positivity
  rw [q, code, abs_le, ← neg_div, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ hn, div_le_iff₀ hn, add_mul, add_mul, div_mul_cancel₀ _ hn.ne',
    div_mul_cancel₀ _ hn.ne']
  exact ⟨by linarith [Int.lt_floor_add_one ((N:ℝ) * clipped m x)],
    by linarith [Int.floor_le ((N:ℝ) * clipped m x)]⟩

theorem q_error (h : 0 < N) {x : ℝ} (hx : |x| ≤ m) : |q m N x - x| ≤ 1/(N:ℝ) := by
  have he : clipped m x = x := by
    rw [clipped, min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  have ha := grid_error m h x
  rwa [he] at ha

theorem q_bound (m : ℕ) (h : 0 < N) (x : ℝ) : |q m N x| ≤ (m:ℝ)+1 := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast h
  have ht : (1:ℝ)/N ≤ 1 := div_le_self zero_le_one hh
  have he := abs_le.mp (grid_error m h x)
  have hu : clipped m x ≤ m := max_le (by linarith [(Nat.cast_nonneg (α := ℝ) m)]) (min_le_left _ _)
  have hl : -(m:ℝ) ≤ clipped m x := le_max_left _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem code_bound (m : ℕ) (h : 0 < N) (x : ℝ) : |code m N x| ≤ (N:ℤ)*(m+1) := by
  have hn : 0 < (N:ℝ) := by positivity
  have hh := q_bound m h x
  rw [q, abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm] at hh
  exact_mod_cast hh

variable {r H x x' y y' z z' : ℝ}

theorem product_error (hr : 0 ≤ r) (hH : 0 ≤ H) (hx : |x| ≤ H) (hy : |y'| ≤ H)
    (ex : |x'-x| ≤ r) (ey : |y'-y| ≤ r) : |x'*y' - x*y| ≤ 2*r*H := by
  rw [show x'*y' - x*y = (x'-x)*y' + x*(y'-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ex hy (abs_nonneg _) hr)
    (mul_le_mul hx ey (abs_nonneg _) hH)).trans (by linarith)

theorem triple_error (hr : 0 ≤ r) (hH : 0 ≤ H) (hx : |x| ≤ H) (hy : |y| ≤ H)
    (hy' : |y'| ≤ H) (hz : |z'| ≤ H) (ex : |x'-x| ≤ r) (ey : |y'-y| ≤ r)
    (ez : |z'-z| ≤ r) : |x'*y'*z' - x*y*z| ≤ 3*r*H^2 := by
  rw [show x'*y'*z' - x*y*z = (x'*y'-x*y)*z' + (x*y)*(z'-z) by ring]
  refine (abs_add_le _ _).trans ?_
  have eq : |x*y| ≤ H*H := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hH
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (product_error hr hH hx hy' ex ey) hz (abs_nonneg _)
    (by positivity)) (mul_le_mul eq ez (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem piece_error {s s' A A' t u v : ℝ} (ht : |t| ≤ 1)
    (hs : |s'-s| ≤ u) (ha : |A'-A| ≤ v) :
    |piece s' A' t - piece s A t| ≤ u + v := by
  rw [show piece s' A' t - piece s A t = t*(s'-s) - t^2*(A'-A)/2 by unfold piece; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := mul_le_of_le_one_left (abs_nonneg (A'-A)) (pow_le_one₀ (abs_nonneg t) ht (n := 2))
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ht).trans hs)
    (by linarith [abs_nonneg (A'-A)])

theorem score_error (k : ℕ) {s s' A A' u v : ℝ}
    (hs : |s'-s| ≤ u) (ha : |A'-A| ≤ v) :
    |score k A' s' - score k A s| ≤ u + v := by
  have h (t : Fin (k+1)) := abs_le.mp (piece_error (fwd_le t) hs ha)
  have sup (s A : ℝ) (t : Fin (k+1)) : piece s A (fwd t) ≤ score k A s :=
    le_sup' (fun p : Fin (k+1) => piece s A (fwd p)) (mem_univ t)
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rw [← le_sub_iff_add_le',score]
    exact sup'_le _ _ fun t _ => by linarith [(h t).1, sup s' A' t]
  · rw [score]
    exact sup'_le _ _ fun t _ => by linarith [(h t).2, sup s A t]


theorem score_le (k : ℕ) (s : ℝ) {A : ℝ} (ha : 0 ≤ A) : score k A s ≤ |s| := by
  rw [score]
  refine sup'_le _ _ fun t _ => ?_
  have ht : fwd t * s ≤ |s| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (fwd_le t))
  exact le_trans (sub_le_self _ (by positivity)) ht

theorem sum_error {J : Type*} [Fintype J] (f g : J → ℝ) (u : ℝ)
    (h : ∀ j, |f j - g j| ≤ u) :
    |(∑ j, f j) - ∑ j, g j| ≤ Fintype.card J * u := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h j)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem sum_bound {J : Type*} [Fintype J] (f : J → ℝ) (u : ℝ) (h : ∀ j, |f j| ≤ u) :
    |∑ j, f j| ≤ Fintype.card J * u := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h j)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

end
end MultiView.Many.Finite
