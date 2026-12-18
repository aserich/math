module
public import Bethe.RegularCritical

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


theorem critical_signs (hd : 2 < d) (hc : 1 < c) : Signs d c (critical d c) (shift d c) := by
  have he := shift_eq hd (show 0 < c by linarith)
  have hh := critical_eq hd hc
  exact three_roots (by linarith) (shift_pos hd hc) (mid_defect he hh) (high_defect he hh)

theorem critical_tie (hd : 2 < d) (hc : 1 < c) :
    phi d c (critical d c) (2*shift d c) = phi d c (critical d c) 0 :=
  high_phi (by linarith) (critical_pos hd hc).le (shift_eq hd (by linarith)) (critical_eq hd hc)

theorem critical_opt (hd : 2 < d) (hc : 1 < c) (t : ℝ) :
    Opt d c (critical d c) t ↔ t = 0 ∨ t = 2*shift d c :=
  (critical_signs hd hc).opt_iff (by linarith) (by linarith) (critical_pos hd hc).le
    (shift_pos hd hc) (critical_tie hd hc)

theorem sublinear (hd : 2 < d) (hc : 1 < c) : critical d c < linear d c := by
  have he := (critical_signs hd hc).at_zero
  rw [slope,rho_zero,mul_zero,exp_zero] at he
  rw [linear,lt_div_iff₀ (by linarith)]
  linarith

theorem crossing_factor (hc : 1 < c) (hr : 1 ≤ r) (hs : r < s) :
    0 < c*(s-r)*(2*r*s+(c-1)*(s+r)-2*c) := by
  refine mul_pos (mul_pos (by linarith) (sub_pos.mpr hs)) ?_
  have h1 : 1 < r*s := one_lt_mul_of_le_of_lt hr (hr.trans_lt hs)
  have h2 := mul_le_mul_of_nonneg_left (show 2 ≤ s+r by linarith) (sub_nonneg.mpr hc.le)
  linarith

theorem crossing_ratio (hc : 1 < c) (hr : 1 ≤ r) (hs : r < s) (ha : 0 ≤ a) (hb : a < b) :
    A c a s / A c a r < A c b s / A c b r := by
  have hc' : 0 < c := by linarith
  have hr' : 0 < r := by linarith
  rw [div_lt_div_iff₀ (A_pos hc' ha hr') (A_pos hc' (ha.trans hb.le) hr')]
  have he := mul_pos (sub_pos.mpr hb) (crossing_factor hc hr hs)
  unfold A
  linarith only [he]

theorem single_crossing (hd : 1 < d) (hc : 1 < c) (hu : 0 ≤ u) (hv : u < v)
    (ha : 0 ≤ a) (hb : a < b) :
    phi d c a v - phi d c a u < phi d c b v - phi d c b u := by
  have hc' : 0 < c := by linarith
  have ha' (x : ℝ) := A_pos hc' ha (rho_pos d x)
  have hb' (x : ℝ) := A_pos hc' (ha.trans hb.le) (rho_pos d x)
  have hh := Real.log_lt_log (div_pos (ha' v) (ha' u))
    (crossing_ratio hc (rho_one hd hu) (rho_mono hd hv) ha hb)
  rw [log_div (ha' v).ne' (ha' u).ne',log_div (hb' v).ne' (hb' u).ne'] at hh
  unfold phi
  linarith only [mul_lt_mul_of_pos_left hh (show 0 < d by linarith)]

theorem below (hd : 2 < d) (hc : 1 < c) (hw : 0 ≤ w) (hl : w < critical d c)
    (hv : 0 < v) : phi d c w v < phi d c w 0 := by
  have hh := single_crossing (by linarith : 1 < d) hc le_rfl hv hw hl
  have ho := ((critical_opt hd hc 0).mpr (Or.inl rfl)).2 v hv.le
  linarith

theorem below_value_eq (hd : 2 < d) (hc : 1 < c) (hw : 0 ≤ w) (hl : w ≤ critical d c) :
    value d c w = phi d c w 0 := by
  apply Opt.value_eq
  rcases hl.eq_or_lt with he|hl
  · rw [he]; exact (critical_opt hd hc 0).mpr (Or.inl rfl)
  refine ⟨le_rfl,fun x hx => ?_⟩
  rcases hx.eq_or_lt with rfl|hx
  · exact le_rfl
  exact (below hd hc hw hl hx).le

theorem above (hd : 2 < d) (hc : 1 < c) (hl : critical d c < w)
    (hv : v < 2*shift d c) (hv0 : 0 ≤ v) :
    phi d c w v < phi d c w (2*shift d c) := by
  have hh := single_crossing (by linarith : 1 < d) hc hv0 hv (critical_pos hd hc).le hl
  have ho := ((critical_opt hd hc _).mpr (Or.inr rfl)).2 v hv0
  linarith

theorem above_value (hd : 2 < d) (hc : 1 < c) (hl : critical d c < w) :
    phi d c w 0 < value d c w := by
  have hh := mul_pos (by norm_num : (0:ℝ) < 2) (shift_pos hd hc)
  exact (above hd hc hl hh le_rfl).trans_le (below_value (by linarith) (by linarith)
    ((critical_pos hd hc).trans hl).le hh.le)

end
end Bethe.Regular
