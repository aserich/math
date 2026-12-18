module
public import Sockets.Cold

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {a b d t ε δ h C : ℝ} {n N l : ℕ}

/-- Raw penalty in units of total divergence, zero whenever the
    number of vacant rows is at least 2 δ n. -/
def wall (a δ : ℝ) (n : ℕ) (r : ℝ) :=
  a * (max (2*δ*n-r) 0)^2 / n

theorem wall_nn (ha : 0 ≤ a) (δ : ℝ) (n : ℕ) (r : ℝ) :
    0 ≤ wall a δ n r := by unfold wall;positivity

theorem wall_zero (a : ℝ) {r : ℝ} (h : 2*δ*n ≤ r) : wall a δ n r = 0 := by
  simp [wall,max_eq_right (sub_nonpos.mpr h)]

theorem wall_slack [NeZero n] {r : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hC : C ≤ a*δ^2)
    (h : wall a δ n r < n*C) : δ*n < r := by
  by_contra! hr
  have he : δ*n ≤ max (2*δ*n-r) 0 := le_max_of_le_left (by linarith)
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) ha
  have hu := mul_le_mul_of_nonneg_right hC (sq_nonneg (n:ℝ))
  rw [wall,div_lt_iff₀ (cast_pos n)] at h
  linarith

theorem hinge_curve (x : ℝ) :
    (max (x-1) 0)^2 + (max (x+1) 0)^2 - 2*(max x 0)^2 ≤ 2 := by
  rcases _root_.le_total 1 x with h|h
  · rw [max_eq_left (by linarith : 0 ≤ x-1),max_eq_left (by linarith : 0 ≤ x+1),
      max_eq_left (by linarith : 0 ≤ x)]
    linarith
  rw [max_eq_right (by linarith : x-1 ≤ 0)]
  rcases _root_.le_total 0 x with hv|hv
  · rw [max_eq_left (by linarith : 0 ≤ x+1),max_eq_left hv]
    linarith [sq_nonneg (x-1)]
  have he : max (x+1) 0 ≤ 1 := max_le (by linarith) zero_le_one
  rw [max_eq_right hv]
  linarith [pow_le_pow_left₀ (le_max_right _ _) he 2]

theorem wall_curve (ha : 0 ≤ a) (δ : ℝ) (n : ℕ) (r : ℝ) :
    wall a δ n (r+1) + wall a δ n (r-1) - 2*wall a δ n r ≤ 2*a*(n:ℝ)⁻¹ := by
  have he := mul_le_mul_of_nonneg_left (hinge_curve (2*δ*n-r)) ha
  unfold wall
  rw [show 2*δ*n-(r+1) = 2*δ*n-r-1 by ring, show 2*δ*n-(r-1) = 2*δ*n-r+1 by ring,
    ← add_div,← mul_div_assoc,← sub_div,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end
end Sockets

