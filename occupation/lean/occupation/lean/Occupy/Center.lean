module
public import Occupy.Square
public import Occupy.Interior

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

def inside (A : Batch r s d) (δ : ℝ) :=
  (support A).filter (fun j => |diff A j| ≤ δ)

theorem Params.left_pos (P : Params r s d) : 0 < leftCoeff r s d := by
  have := P.hr
  have := P.tilt_pos
  have := mid_pos P.hr P.hs
  unfold leftCoeff
  positivity

theorem right_pos (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) :
    0 < rightCoeff r s := by
  have hx : (3:ℝ) ≤ r+s := by exact_mod_cast hk
  have hy : (0:ℝ) < r+s-1 := by linarith
  have := mid_pos hr hs
  unfold rightCoeff
  positivity

theorem center_bound (P : Params r s d) (ha : leftCoeff r s d < x)
    (hb : rightCoeff r s < y) (hp : 0 < 1-4*x*y) (ht : 0 < t) :
    ∃ δ > 0, ∀ᶠ A in large r s d, ∑ j ∈ inside A δ, W A j ≤
      (√(d:ℝ)+t) * ((1/d+t) / √(1-4*x*y)) := by
  have hx := P.left_pos.trans ha
  have hy := (right_pos P.hr P.hs P.hk).trans hb
  obtain ⟨a,ha0,ga⟩ := rate_quadratic P ha
  obtain ⟨b,hb0,gb⟩ := all_tilts P hb hy ht
  obtain ⟨c,hc0,gc⟩ := interior_pre P ht
  let δ := min a (min b c)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  filter_upwards [gb,gc] with X hb' hc'
  have hg (j : ℕ) (hj : j ∈ inside X δ) : |diff X j| ≤ b :=
    le_trans (mem_filter.mp hj).2 ((min_le_right _ _).trans (min_le_left _ _))
  have hs := square_bound X.mpos hx hp (L X) (diff X) (inside X δ) (hb' _ hg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨hj,hδ⟩ := mem_filter.mp hj
  have hu := ga (loc X j) (le_trans hδ (min_le_left _ _))
  have hv := hc' j hj (le_trans hδ ((min_le_right _ _).trans (min_le_right _ _)))
  rw [W_formula P hj,mul_comm (L X j),← mul_assoc (√(d:ℝ)+t), mul_assoc (X.m:ℝ) x]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hv
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu X.mpos.le)) (exp_pos _).le (by positivity))
    (colLaw_nonneg _ _ _ _)
end
end Occupy
