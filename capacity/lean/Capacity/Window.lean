module

public import Capacity.Shift

/-! Finite bounds on the cost of displacing or averaging an entropy profile. -/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

theorem lag_right {C : ℝ} (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) C)
    (n j : ℕ) :
    (∑ i ∈ range n, (f (i+j)-f i)) ≤ j*C := by
  have he := sum_range_add f j n
  rw [Nat.add_comm j n, sum_range_add f n j] at he
  have he' : (∑ i ∈ range n, f (i+j)) - ∑ i ∈ range n, f i =
      (∑ i ∈ range j, f (n+i)) - ∑ i ∈ range j, f i := by
    simp_rw [Nat.add_comm _ j]
    linarith
  rw [sum_sub_distrib,he']
  refine le_trans (sub_le_self _ (sum_nonneg (fun i _ ↦ (hf i).1))) ?_
  simpa using sum_le_card_nsmul (range j) _ C (fun i _ ↦ (hf (n+i)).2)

theorem lag_left {C : ℝ} (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) C)
    (n j : ℕ) :
    (∑ i ∈ range n, (f i-f (i-j))) ≤ j*C := by
  have h := lag_right (fun k ↦ f (k-j)) (fun k ↦ hf _) n j
  simpa only [Nat.add_sub_cancel] using h

/-- The window discrepancy of a backward average. -/
theorem avg_left {C : ℝ} {w : ℕ} (hw : 0 < w)
    (f a : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) C)
    (ha : ∀ i, (w:ℝ)*a i = ∑ j ∈ range w, (f i-f (i-j))) (n : ℕ) :
    (∑ i ∈ range n, a i) ≤ w*C := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hw : (0:ℝ) < w)
  rw [mul_sum]
  simp_rw [ha]
  rw [sum_comm]
  have h : ∀ j ∈ range w, (∑ i ∈ range n, (f i-f (i-j))) ≤ w*C := by
    intro j hj
    exact (lag_left f hf n j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hj).le) ((hf 0).1.trans (hf 0).2))
  simpa using sum_le_card_nsmul (range w) _ _ h

/-- The window discrepancy of a forward average. -/
theorem avg_right {C : ℝ} {w : ℕ} (hw : 0 < w)
    (f b : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) C)
    (hb : ∀ i, (w:ℝ)*b i = ∑ j ∈ range w, (f (i+j)-f i)) (n : ℕ) :
    (∑ i ∈ range n, b i) ≤ w*C := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hw : (0:ℝ) < w)
  rw [mul_sum]
  simp_rw [hb]
  rw [sum_comm]
  have h : ∀ j ∈ range w, (∑ i ∈ range n, (f (i+j)-f i)) ≤ w*C := by
    intro j hj
    exact (lag_right f hf n j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hj).le) ((hf 0).1.trans (hf 0).2))
  simpa using sum_le_card_nsmul (range w) _ _ h

/-- Average the time tick at each position. -/
theorem time_bound {E : Type*} [Preorder E] {c : Comparison E} {w : ℕ}
    (p : ℕ → Profile c w) (n T : ℕ) {C : ℝ}
    (hb : ∀ i, c.entropy ((p 0).μ i) ≤ C)
    (he : ∀ i, 0 ≤ c.entropy ((p T).μ i))
    (tick : ∀ t i, (p t).τ i =
        c.entropy ((p t).μ i) - c.entropy ((p (t+1)).μ i)) :
    (∑ t ∈ range T, ∑ i ∈ range n, (p t).τ i) ≤ n*C := by
  rw [sum_comm]
  have h : ∀ i ∈ range n, ∑ t ∈ range T, (p t).τ i ≤ C := by
    intro i _
    simp_rw [tick]
    rw [sum_range_sub' (fun t ↦ c.entropy ((p t).μ i))]
    exact le_trans (sub_le_self _ (he i)) (hb i)
  simpa using sum_le_card_nsmul (range n) _ _ h

end
end Capacity

