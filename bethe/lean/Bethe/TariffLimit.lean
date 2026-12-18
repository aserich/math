module
public import Bethe.Tariff

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {d r : ℕ} {W δ c : ℝ} {Q : Palette} {U : ℕ → Tree} {f : ℝ → ℝ}

theorem Observes.bill (h : T.Observes U Q.toPaint) (hf : Tariff W f) (ht : T.Bounded W)
    (hu : ∀ n, (U n).Bounded W) (hq : Q.Mesh W δ) (d : ℕ) :
    Tendsto (fun n => ∫ v, (U n).billCap (more f Q δ) d v ∂(U n).μ)
      atTop (𝓝 (∫ v, T.billCap (more f Q δ) d v ∂T.μ)) := by
  refine h.integral (H:=fun S => S.Bounded W) ht hu 1
    (fun S _ => S.billCap (more f Q δ) d) (C:=d*W) ?_ ?_
  · intro S hs v
    by_cases hv : S.degree v ≤ d
    · exact (more_norm hf hs hq d v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) ht.1)
    rw [billCap,ite_eq_right hv,abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hs.1
  intro S R _ _ v u hv
  rw [billCap,billCap,(code_base hv).2]
  split
  · refine star_match hv ?_
    intro i _ j _ he _
    simp only [more,Palette.eval,he]
  rfl

theorem Local.series (h : T.Local U W) (hw : 0 ≤ W) :
    ∃ Q : ℕ → Palette, (∀ n, (Q n).Mesh W (bias n)) ∧ ∀ n, T.Observes U (Q n).toPaint := by
  choose P hp he using fun n => h (bias n) (bias_pos n)
  choose A ha hm using fun n => (hp n).extend hw
  exact ⟨A,hm,fun n => by rw [ha];exact he n⟩

theorem Local.bill_lower (h : T.Local U W) (hf : Tariff W f) (ht : T.Bounded W)
    (hu : ∀ n, (U n).Bounded W) (hm : T.FiniteMean) (hn : ∀ n, (U n).FiniteMean)
    {b : ℝ} (hb : b < ∫ v, T.bill f v ∂T.μ) :
    ∀ᶠ n in atTop, b < ∫ v, (U n).bill f v ∂(U n).μ := by
  obtain ⟨A,ha,ho⟩ := h.series ht.1
  obtain ⟨d,hd⟩ := ((more_limit hf ht hm ha).eventually (lt_mem_nhds hb)).exists
  filter_upwards [((ho d).bill hf ht hu (ha d) d).eventually (lt_mem_nhds hd)] with n en
  have hi : Integrable ((U n).billCap (more f (A d) (bias d)) d) (U n).μ :=
    int_bound (billCap_meas (more_m hf _ _) _ _) (L:=d*W) fun v => by
      by_cases hv : (U n).degree v ≤ d
      · exact (more_norm hf (hu n) (ha d) d v).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) ht.1)
      rw [billCap,ite_eq_right hv,abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) ht.1
  exact lt_of_lt_of_le en (integral_mono hi (bill_int hf (hu n) (hn n))
    (more_lower hf (hu n) (ha d) d))

theorem Tariff.rest (hf : Tariff W f) : Tariff W (fun x => W - f x) := by
  refine ⟨measurable_const.sub hf.meas,fun x hx =>
    ⟨sub_nonneg.mpr (hf.band _ hx).2,sub_le_self _ (hf.band _ hx).1⟩,?_⟩
  intro x hx y hy
  rw [sub_sub_sub_cancel_left,abs_sub_comm (f y)]
  exact hf.lip x hx y hy

theorem bill_diff (hf : Tariff W f) (ht : T.Bounded W) (hm : T.FiniteMean) :
    (∫ v, T.bill (fun x => W-f x) v ∂T.μ) = T.degreeMean * W - ∫ v, T.bill f v ∂T.μ := by
  have he (v) : T.bill (fun x => W-f x) v = T.degree v * W - T.bill f v := by
    unfold bill star
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul];rfl
  simp_rw [he]
  rw [integral_sub (Integrable.mul_const hm W) (bill_int hf ht hm),integral_mul_const];rfl

theorem Local.bill_limit (h : T.Local U W) (hf : Tariff W f) (ht : T.Bounded W)
    (hu : ∀ n, (U n).Bounded W) (hm : T.FiniteMean) (hn : ∀ n, (U n).FiniteMean)
    (he : Tendsto (fun n => (U n).degreeMean) atTop (𝓝 T.degreeMean)) :
    Tendsto (fun n => ∫ v, (U n).bill f v ∂(U n).μ) atTop (𝓝 (∫ v, T.bill f v ∂T.μ)) := by
  refine tendsto_order.mpr ⟨fun _ hb => h.bill_lower hf ht hu hm hn hb,?_⟩
  intro b hb
  obtain ⟨z,hz,hz'⟩ := exists_between hb
  have hil : T.degreeMean * W - z < (∫ v, T.bill (fun x => W-f x) v ∂T.μ) := by
    rw [bill_diff hf ht hm];linarith
  filter_upwards [h.bill_lower hf.rest ht hu hm hn hil,
    (he.mul_const W).eventually (gt_mem_nhds (show T.degreeMean*W < T.degreeMean*W + (b-z)
      from lt_add_of_pos_right _ (sub_pos.mpr hz')))] with n h₁ h₂
  rw [bill_diff hf (hu n) (hn n)] at h₁
  change (U n).degreeMean * W < _ at h₂
  linarith

end
end Bethe.Tree
