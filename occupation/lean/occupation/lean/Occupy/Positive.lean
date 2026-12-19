module
public import Occupy.Tail

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

theorem barrier_lower {a x : ℝ} (ha : 0 < a) (h : x < a) :
    x ≤ a*(log a - log (a-x)) := by
  have pos := sub_pos.mpr h
  have z := log_le_sub_one_of_pos (div_pos pos ha)
  rw [log_div pos.ne' ha.ne'] at z
  have v := (le_div_iff₀ ha).mp (show log (a-x)-log a+1 ≤ (a-x)/a by linarith)
  linarith only [v]

theorem cut_lower {r s u : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : 0 ≤ u) :
    r*s/(r+s)*exp (-u) ≤ cut r s u := by
  have h := exp_le_one_iff.mpr (show -u ≤ 0 by linarith)
  have d : disc r s u * exp (-u) ≤ r+s := by
    have h2 := exp_le_one_iff.mpr (show -2*u ≤ 0 by linarith)
    have a := mul_le_mul_of_nonneg_left h2 (sq_nonneg (r-s))
    nlinarith only [a,scaled_sq hr hs u,hr,hs]
  have ds : (r+s+disc r s u) * exp (-u) ≤ 2*(r+s) := by
    linarith only [d,mul_le_mul_of_nonneg_left h (show 0 ≤ r+s by positivity)]
  have := disc_pos hr hs u
  unfold cut
  field_simp
  linarith only [ds]

theorem pot_pos {r s : ℕ} (hr : (0:ℝ) < r) (hs : (0:ℝ) < s) {c : ℝ} (hc : 1 < 2*c) :
    ∀ᶠ u in atTop, 0 < potential r s c u := by
  have pc : 0 < c := by linarith
  have h := (vanish (sub_pos.mpr hc)).const_mul (mass r s c 0)
  rw [mul_zero] at h
  have hp : 0 < 2*c*(r*s/((r:ℝ)+s)) := by positivity
  filter_upwards [eventually_ge_atTop 0,h.eventually (gt_mem_nhds hp)] with u hu hv
  have t := mul_lt_mul_of_pos_right hv (exp_pos (-u))
  rw [mul_assoc,← exp_add,show -(2*c-1)*u + -u = -2*c*u by ring] at t
  have lt : mass r s c 0 * weight c u < 2*c * cut r s u :=
    lt_of_lt_of_le t (by
      rw [mul_assoc (2*c)]
      exact mul_le_mul_of_nonneg_left (cut_lower hr hs hu) (by positivity))
  have la := barrier_lower hr (cut_left hr hs hu)
  have lb := barrier_lower hs (cut_right hr hs hu)
  have ll := log_le_sub_one_of_pos (mass_pos r s c u)
  unfold potential barrier
  linarith only [mul_le_mul_of_nonneg_left (add_le_add la lb) pc.le,
    ll,(bounds r s pc hu).2,lt]

end
end Occupy

