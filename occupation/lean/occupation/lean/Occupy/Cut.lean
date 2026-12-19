module
public import Occupy.Ratio

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

def cut (r s u : ℝ) := 2*r*s / (r+s+disc r s u)

variable {r s u : ℝ} (hr : 0 < r) (hs : 0 < s)
include hr hs

theorem cut_pos (u : ℝ) : 0 < cut r s u := by
  have := disc_pos hr hs u
  unfold cut
  positivity

theorem cut_rule (u : ℝ) :
    (r+s+disc r s u) * cut r s u = 2*r*s := by
  have := disc_pos hr hs u
  unfold cut
  field_simp

theorem cut_zero : cut r s 0 = r*s/(r+s) := by
  have h := disc_sq hr hs 0
  simp only [mul_zero,exp_zero] at h
  have d : disc r s 0 = r+s := by nlinarith only [h,disc_pos hr hs 0,hr,hs]
  rw [cut,d];field_simp;ring

theorem disc_ge (hu : 0 ≤ u) : r+s ≤ disc r s u := by
  have h := mul_le_mul_of_nonneg_left
    (Real.one_le_exp_iff.mpr (show 0 ≤ 2*u by linarith)) (by positivity : 0 ≤ 4*r*s)
  nlinarith [disc_sq hr hs u,disc_pos hr hs u]

theorem cut_le (hu : 0 ≤ u) : cut r s u ≤ r*s/(r+s) := by
  rw [le_div_iff₀ (by positivity : 0 < r+s)]
  nlinarith only [cut_rule hr hs u, mul_le_mul_of_nonneg_right (disc_ge hr hs hu)
    (cut_pos hr hs u).le]

theorem cut_left (hu : 0 ≤ u) : cut r s u < r := by
  apply lt_of_le_of_lt (cut_le hr hs hu)
  rw [div_lt_iff₀ (by positivity : 0 < r+s)]
  nlinarith

theorem cut_right (hu : 0 ≤ u) : cut r s u < s := by
  apply lt_of_le_of_lt (cut_le hr hs hu)
  rw [div_lt_iff₀ (by positivity : 0 < r+s)]
  nlinarith

theorem cut_sq (u : ℝ) :
    (r-cut r s u)*(s-cut r s u) = cut r s u ^2 * exp (2*u) := by
  have h := cut_rule hr hs u
  apply mul_left_cancel₀ (show 4*r*s ≠ 0 by positivity)
  linear_combination (r+s-disc r s u)*cut r s u*h - 2*r*s*h +
    cut r s u^2 * disc_sq hr hs u

theorem cut_weight (u : ℝ) :
    (r-cut r s u)*(s-cut r s u)*weight 1 u = cut r s u ^2 := by
  rw [cut_sq hr hs,weight,mul_assoc,← exp_add]
  ring_nf
  simp

theorem disc_diff (u : ℝ) :
    HasDerivAt (disc r s) (4*r*s*exp (2*u) / disc r s u) u := by
  have e := ((hasDerivAt_id' u).const_mul 2).exp
  have h := ((e.const_mul (4*r*s)).const_add ((r-s)^2)).sqrt (by dsimp; positivity)
  convert h using 1
  · rfl
  change _ = 4*r*s*(exp (2*u)*(2*1)) / (2*disc r s u)
  have := disc_pos hr hs u
  field_simp

theorem cut_diff (u : ℝ) : HasDerivAt (cut r s)
    (-2*(r-cut r s u)*(s-cut r s u)/disc r s u) u := by
  have dp := disc_pos hr hs u
  have h := (hasDerivAt_const u (2*r*s)).fun_div
    ((disc_diff hr hs u).const_add (r+s)) (by dsimp; positivity)
  convert h using 1
  · rfl
  rw [mul_assoc (-2 : ℝ),cut_sq hr hs]
  unfold cut
  field_simp
  ring

end
end Occupy

