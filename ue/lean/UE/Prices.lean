module
public import UE.Code

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

/-- Deterministic projected ascent for the capacity prices. -/
def clipPrice (x : ℝ) := max 0 (min x 1)

theorem clipped (x : ℝ) : 0 ≤ clipPrice x ∧ clipPrice x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem distance (x u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    (clipPrice x-u)^2 ≤ (x-u)^2 := by
  unfold clipPrice
  rcases le_total x 0 with h|h
  · rw [min_eq_left (h.trans zero_le_one), max_eq_left h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hu, sq_nonneg x]
  rcases le_total x 1 with h'|h'
  · rw [min_eq_left h', max_eq_right h]
  · rw [min_eq_right h', max_eq_right zero_le_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hv), sq_nonneg (x-1)]

theorem stepBudget (p u a b g D : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hb : 0 ≤ b) (hc : b ≤ 1) (ha : 0 ≤ a) (hd : a ≤ D) :
    2*g*((u-p)*(a-b)) ≤ (p-u)^2 - (clipPrice (p+g*(a-b))-u)^2 + g^2*(D+1)^2 := by
  have h : (a-b)^2 ≤ (D+1)^2 := by
    have he : 0 ≤ (D+1-(a-b))*(D+1+(a-b)) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith [distance (p+g*(a-b)) u hu hv, mul_le_mul_of_nonneg_left h (sq_nonneg g)]

/-- One vertex over arbitrarily many rounds, before the price comparison. -/
theorem vertexBudget (T : ℕ) (p a : ℕ → ℝ) (u b g D : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hb : 0 ≤ b) (hc : b ≤ 1) (ha : ∀ t, 0 ≤ a t) (hd : ∀ t, a t ≤ D)
    (hp : p 0 = 0) (hs : ∀ t, p (t+1) = clipPrice (p t+g*(a t-b))) :
    2*g*(∑ t ∈ range T, (u-p t)*(a t-b)) ≤ 1+T*g^2*(D+1)^2 := by
  have h : ∀ k : ℕ, 2*g*(∑ t ∈ range k, (u-p t)*(a t-b)) ≤
      1-(p k-u)^2 + k*g^2*(D+1)^2 := by
    intro k
    induction k with
    | zero =>
      simp only [range_zero, Finset.sum_empty, hp, Nat.cast_zero]
      nlinarith
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_add, Nat.cast_one, hs k]
      linarith [stepBudget (p k) u (a k) b g D hu hv hb hc (ha k) (hd k)]
  linarith [h T, sq_nonneg (p T-u)]

end
end UE

