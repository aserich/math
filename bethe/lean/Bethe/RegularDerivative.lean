module
public import Bethe.RegularScalar

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


def prefactor (d c w v : ℝ) :=
  d*(d-1)*rho d v*c / (A c w (rho d v)*Q d c v)

theorem prefactor_pos (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) (v : ℝ) :
    0 < prefactor d c w v :=
  div_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (rho_pos d v)) hc)
    (mul_pos (A_pos hc hw (rho_pos d v)) (Q_pos hc d v))

theorem A_diff (d c w v : ℝ) :
    HasDerivAt (fun x => A c w (rho d x))
      (2*(d-1)*rho d v*((1+w)*rho d v+c)) v := by
  have he := ((rho_deriv d v).add_const c).pow 2 |>.add
    ((((rho_deriv d v).pow 2).add_const c).const_mul w)
  convert he using 1
  · rfl
  norm_num;ring

theorem phi_deriv (hc : 0 < c) (hw : 0 ≤ w) (d v : ℝ) :
    HasDerivAt (phi d c w) (prefactor d c w v * defect d c w v) v := by
  have ha := A_pos hc hw (rho_pos d v)
  have hq := Q_pos hc d v
  have hd := ((A_diff d c w v).log ha.ne').const_mul (d/2)
  have hh := ((((expon_deriv d v).add_const c).log hq.ne').const_mul (d-1))
  convert hd.sub hh using 1
  · rfl
  change _ = d/2 * (_ / A c w (rho d v)) - (d-1) * (_ / Q d c v)
  unfold prefactor
  field_simp
  rw [A,Q,defect,← rho_mul d v]
  ring

theorem phi_continuous (hc : 0 < c) (hw : 0 ≤ w) (d : ℝ) :
    Continuous (phi d c w) :=
  continuous_iff_continuousAt.mpr fun v => (phi_deriv hc hw d v).continuousAt

theorem defect_continuous (d c w : ℝ) : Continuous (defect d c w) :=
  continuous_iff_continuousAt.mpr fun v => (defect_deriv d c w v).continuousAt

theorem slope_continuous (d c w : ℝ) : Continuous (slope d c w) :=
  continuous_iff_continuousAt.mpr fun v => (slope_deriv d c w v).continuousAt

theorem defect_neg (hc : 0 < c) (hw : 0 ≤ w) (d : ℝ) (hv : log (1+w) < v) :
    defect d c w v < 0 := by
  have hr := rho_pos d v
  rw [defect_ratio,sub_neg,← div_lt_iff₀ (by positivity : 0 < rho d v+c+w)]
  exact (Real.log_lt_iff_lt_exp (by positivity)).mp ((g_le hc hw ((d-1)*v)).trans_lt hv)

theorem phi_incr (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) (ht : a < b)
    (h : ∀ t ∈ Set.Ioo a b, 0 < defect d c w t) : phi d c w a < phi d c w b := by
  have hh := strictMonoOn_of_deriv_pos (convex_Icc a b)
    (phi_continuous hc hw d).continuousOn (by
      intro x hx
      rw [interior_Icc] at hx
      rw [(phi_deriv hc hw d x).deriv]
      exact mul_pos (prefactor_pos hd hc hw x) (h x hx))
  exact hh (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht

theorem phi_decr (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) (ht : a < b)
    (h : ∀ t ∈ Set.Ioo a b, defect d c w t < 0) : phi d c w b < phi d c w a := by
  have hh := strictAntiOn_of_deriv_neg (convex_Icc a b)
    (phi_continuous hc hw d).continuousOn (by
      intro x hx
      rw [interior_Icc] at hx
      rw [(phi_deriv hc hw d x).deriv]
      exact mul_neg_of_pos_of_neg (prefactor_pos hd hc hw x) (h x hx))
  exact hh (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht

end
end Bethe.Regular
