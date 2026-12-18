module
public import Bethe.RegularCrossing

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


def rate (d c w v : ℝ) :=
  d/2*((rho d v ^ 2+c)/A c w (rho d v))

theorem rate_derive (hc : 0 < c) (hw : 0 ≤ w) (d v : ℝ) :
    HasDerivAt (fun t => phi d c t v) (rate d c w v) w := by
  have he := ((hasDerivAt_id' w).mul_const (rho d v ^ 2+c)).const_add ((rho d v+c)^2)
  have hh := ((he.log (A_pos hc hw (rho_pos d v)).ne').const_mul (d/2)).sub_const
    ((d-1)*log (Q d c v))
  simpa only [one_mul,rate,phi,A] using hh

theorem rate_cont (hc : 0 < c) (hw : 0 ≤ w) (d : ℝ) : Continuous (rate d c w) := by
  unfold rate
  apply continuous_const.mul
  refine Continuous.div ?_ ?_ (fun v => (A_pos hc hw (rho_pos d v)).ne')
  · unfold rho; fun_prop
  unfold A rho; fun_prop

theorem rate_mono (hd : 1 < d) (hc : 1 < c) (hw : 0 ≤ w)
    (hu : 0 ≤ u) (hv : u < v) : rate d c w u < rate d c w v := by
  have hc' : 0 < c := by linarith
  apply mul_lt_mul_of_pos_left _ (by linarith : 0 < d/2)
  rw [div_lt_div_iff₀ (A_pos hc' hw (rho_pos _ _)) (A_pos hc' hw (rho_pos _ _))]
  have hh := crossing_factor hc (rho_one hd hu) (rho_mono hd hv)
  unfold A
  linarith only [hh]

theorem rate_le (hd : 1 < d) (hc : 1 < c) (hw : 0 ≤ w) (v : ℝ) :
    rate d c w v ≤ d/2 := by
  apply mul_le_of_le_one_right (by linarith)
  have hr := rho_pos d v
  have hc' : 0 < c := by linarith
  rw [div_le_one (A_pos hc' hw hr)]
  unfold A
  nlinarith only [mul_nonneg hw (show 0 ≤ rho d v ^2 + c by positivity),
    mul_nonneg hc'.le (sub_nonneg.mpr hc.le),mul_nonneg hc'.le hr.le]

theorem phi_tangent (hd : 1 < d) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℝ) :
    phi d c b v - phi d c a v ≤ rate d c a v*(b-a) := by
  have hl := A_pos hc ha (rho_pos d v)
  have hr := A_pos hc hb (rho_pos d v)
  have he := log_le_sub_one_of_pos (div_pos hr hl)
  rw [log_div hr.ne' hl.ne'] at he
  have hf : A c b (rho d v)/A c a (rho d v)-1 =
      ((rho d v^2+c)/A c a (rho d v)) * (b-a) := by
    field_simp
    unfold A
    ring
  rw [hf] at he
  rw [phi,phi,rate]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ d by linarith)]

theorem phi_mono (hd : 1 < d) (hc : 0 < c) (ha : 0 ≤ a) (hb : a ≤ b) (v : ℝ) :
    phi d c a v ≤ phi d c b v := by
  unfold phi
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_left (log_le_log (A_pos hc ha (rho_pos _ _))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))) (by linarith)

end
end Bethe.Regular
