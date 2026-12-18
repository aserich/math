module
public import Bethe.RegularBranch

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


def choice (d c w : ℝ) :=
  if h : ∃ t, Opt d c w t then h.choose else 0

theorem choice_opt (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) :
    Opt d c w (choice d c w) := by
  have he := opt_exists hd hc hw
  rw [choice,dite_eq_left he]
  exact he.choose_spec

theorem Opt.high (hd : 2 < d) (hc : 1 < c) (hl : critical d c < w)
    (ht : Opt d c w t) : 2*shift d c ≤ t := by
  by_contra! h
  have h0 := shift_pos hd hc
  exact (ht.2 _ (by positivity : 0 ≤ 2*shift d c)).not_gt (above hd hc hl h ht.1)

theorem tail (hd : 2 < d) (hc : 1 < c) (hy : 2*shift d c < y) (ht : y ≤ t) :
    phi d c (critical d c) t ≤ phi d c (critical d c) y := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  exact (phi_decr (by linarith) (by linarith) (critical_pos hd hc).le ht
    (fun z hz => (critical_signs hd hc).right z (hy.trans hz.1))).le

theorem jump_size (hd : 2 < d) (hc : 1 < c) :
    Tendsto (choice d c) (𝓝[>] (critical d c)) (𝓝 (2*shift d c)) := by
  have hd' : 1 < d := by linarith
  have hc' : 0 < c := by linarith
  have hk := critical_pos hd hc
  have h0 := shift_pos hd hc
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hy.trans_le ((choice_opt hd' hc' (hk.le.trans (le_of_lt hw))).high hd hc hw)
  intro y hy
  have hstrict : phi d c (critical d c) y < phi d c (critical d c) 0 :=
    (critical_signs hd hc).strict hd' hc' hk.le (critical_tie hd hc) (by linarith) hy.ne'
  have ht : Tendsto (fun w => d/2*(w-critical d c)) (𝓝[>] (critical d c)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=d/2)).mul
      ((show Tendsto id (𝓝[>] (critical d c)) (𝓝 (critical d c)) from
        tendsto_id.mono_left nhdsWithin_le_nhds).sub_const
        (critical d c))
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hstrict)),
    self_mem_nhdsWithin] with w hw hw'
  have h : critical d c < w := hw'
  have hw0 := (hk.trans h).le
  have hu := choice_opt hd' hc' hw0
  by_contra! he
  have he₁ := tail hd hc hy he
  have he₂ := phi_tangent hd' hc' hk.le hw0 (choice d c w)
  have he₃ := mul_le_mul_of_nonneg_right (rate_le hd' hc hk.le (choice d c w))
    (sub_nonneg.mpr h.le)
  have he₄ := (phi_mono hd' hc' hk.le h.le 0).trans (hu.2 _ le_rfl)
  linarith only [hw,he₁,he₂,he₃,he₄]

end
end Bethe.Regular
