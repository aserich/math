module
public import Occupy.Positive

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

def total (r s : ℝ) := (r+s) * log (r+s) - r*log r - s*log s

theorem center {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    barrier r s (cut r s 0) = total r s := by
  have h : 0 < r+s := by positivity
  rw [cut_zero hr hs,barrier,total,
    show r - r*s/(r+s) = r^2/(r+s) by field_simp;ring,
    show s - r*s/(r+s) = s^2/(r+s) by field_simp;ring,
    log_div (by positivity) h.ne',log_div (by positivity) h.ne',log_pow,log_pow]
  push_cast
  ring

theorem total_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < total r s := by
  rw [← center hr hs,barrier]
  have h := cut_pos hr hs 0
  linarith only [h,barrier_lower hr (cut_left hr hs le_rfl),barrier_lower hs (cut_right hr hs le_rfl)]

theorem signs {r s : ℕ} (hr : (0:ℝ) < r) (hs : (0:ℝ) < s) {c : ℝ}
    (hc : 1 < 2*c) (lt : c < 1) (u v : ℝ) (hu : 0 < u) (huv : u < v)
    (gu : slopeGap r s c u = 0) (gv : slopeGap r s c v = 0)
    (up : 0 ≤ deriv (slopeGap r s c) u) (down : deriv (slopeGap r s c) v ≤ 0) :
    False := by
  have pc : 0 < c := by linarith
  have hv := hu.trans huv
  have p (x : ℝ) (hx : 0 < x) :
      0 < 4*c*(r-cut r s x)*(s-cut r s x)/disc r s x :=
    div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr (cut_left hr hs hx.le)))
      (sub_pos.mpr (cut_right hr hs hx.le))) (disc_pos hr hs x)
  rw [contact hr hs pc hu gu] at up
  rw [contact hr hs pc hv gv] at down
  have low := nonneg_of_mul_nonneg_right up (p u hu)
  have high := nonpos_of_mul_nonpos_right down (p v hv)
  have h := factor_dec hr hs hc lt (mem_Ioi.mpr hu) (mem_Ioi.mpr hv) huv
  linarith only [low,high,mul_lt_mul_of_pos_left h pc]

/-- Bound on the entire positive-overlap half. -/
theorem above {r s : ℕ} (hr : (0:ℝ) < r) (hs : (0:ℝ) < s) {c : ℝ}
    (hc : 1 < 2*c) (lt : c < 1)
    (cost : log ((r+s).choose r) ≤ c*total r s) {u : ℝ} (hu : 0 ≤ u) :
    log (mass r s c u) ≤ c * barrier r s (cut r s u) := by
  have init : 0 ≤ potential r s c 0 := by
    rw [potential,center hr hs,mass_zero,sub_nonneg]
    exact cost
  exact sub_nonneg.mp (no_dip (fun x a => pot_diff hr hs c a)
    (fun x _ => (gap_diff hr hs c x).differentiableAt) init
    (pot_lim hr hs (by linarith)) (pot_pos hr hs hc) (signs hr hs hc lt) hu)

end
end Occupy

