module
public import Bethe.Extinction
public import Bethe.GWFactors

@[expose] public section
namespace Bethe.Excess
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Channel
variable {c w t r x y u v : ℝ}

theorem log_step (hr : 1 ≤ r) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    log (1+(w+t)/r) - log (1+w/r) ≤ t*(1/(r+w)) := by
  have hp : 0 < r := by linarith
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

theorem log_reverse (hr : 1 ≤ r) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    t*(1/(r+w)) - t^2 ≤ log (1+(w+t)/r) - log (1+w/r) := by
  have hp : 0 < r := by linarith
  have ha : 1 ≤ r+w := by linarith
  have hb : 1 ≤ r+w+t := by linarith
  have he : log (1+w/r) - log (1+(w+t)/r) ≤ -t/(r+w+t) := by
    rw [← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have hs : t*(1/(r+w)) + -t/(r+w+t) ≤ t^2 := by
    have hh := one_le_mul_of_one_le_of_one_le ha hb
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  linarith

def rate (c w : ℝ) (a : Bool × Bool) :=
  if a.1 = a.2 then (if a.1 then 1/(1+w) else 1/(c+w)) else 0

theorem weight_step (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t) (a : Bool × Bool) :
    log (W c (w+t) a) ≤ log (W c w a) + t := by
  have step {r : ℝ} (hr : 1 ≤ r) : log (1+(w+t)/r) ≤ log (1+w/r)+t := by
    have h := log_step hr hw ht
    have hi := mul_le_of_le_one_right ht (one_div_le_one_div_of_le one_pos
      (show 1 ≤ r+w by linarith) |>.trans_eq (one_div_one))
    linarith
  unfold W
  split_ifs
  · simpa only [div_one] using step (le_refl 1)
  · exact step hc
  exact le_add_of_nonneg_right ht

theorem weight_reverse (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t) (a : Bool × Bool) :
    t * rate c w a - t^2 ≤ log (W c (w+t) a) - log (W c w a) := by
  unfold W rate
  split_ifs
  · simpa only [div_one] using log_reverse (le_refl 1) hw ht
  · exact log_reverse hc hw ht
  rw [mul_zero,sub_self];exact sub_nonpos.mpr (sq_nonneg t)

theorem expected_rate (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) :
    (Fit.joint hc hw h).E (rate c w) = same c u v / M c w u v := by
  have hm := Channel.pos hc hw h.hu h.hv
  change (∑ z, Fit.atom c w u v z * rate c w z) = _
  rw [Fintype.sum_prod_type]
  simp [Fit.atom,W,rate]
  unfold same
  field_simp

theorem rate_lower (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v)
    (hu : Allowed c u) (hv : Allowed c v) :
    1/(1+c+w) ≤ (Fit.joint hc hw h).E (rate c w) := by
  have he : floorProb c ≤ same c u v :=
    (same_floor hc _).symm.trans_le (same_mono hc hv hu.1)
  have hs := (div_le_iff₀ (by positivity : 0 < 1+c)).mp he
  rw [expected_rate,div_le_div_iff₀ (by positivity) (Channel.pos hc hw h.hu h.hv),M]
  linarith

end
end Bethe.Excess
