module
public import Bethe.Response

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable {c w x y W t s L : ℝ}


def gDen (c w x : ℝ) :=
  (1+w)*exp x + c*(c+w)*exp (-x) + ((1+w)*(c+w)+c)

def dg (c w x : ℝ) := w*(1+c+w)/gDen c w x

theorem gDen_pos (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) : 0 < gDen c w x := by
  unfold gDen;positivity

theorem gDen_mul (c w x : ℝ) :
    gDen c w x * exp x = ((1+w)*exp x+c)*(exp x+c+w) := by
  unfold gDen;rw [exp_neg];field_simp;ring

theorem g_diff (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) : HasDerivAt (g c w) (dg c w x) x := by
  have h1 := (((hasDerivAt_exp x).const_mul (1+w)).add_const c).log (by dsimp;positivity)
  have h2 := (((hasDerivAt_exp x).add_const c).add_const w).log (by dsimp;positivity)
  have hf : g c w = fun t => log ((1+w)*exp t+c) - log (exp t+c+w) :=
    funext fun t => log_div (by positivity) (by positivity)
  have hd : dg c w x = (1+w)*exp x/((1+w)*exp x+c) - exp x/(exp x+c+w) := by
    rw [dg,← mul_div_mul_right _ _ (exp_pos x).ne',gDen_mul]
    field_simp
    ring
  rw [hf,hd]
  exact h1.sub h2

theorem dg_nn (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) : 0 ≤ dg c w x :=
  div_nonneg (by positivity) (gDen_pos hc hw x).le

theorem dg_lt (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) : dg c w x < 1 := by
  rw [dg,div_lt_one (gDen_pos hc hw _)]
  unfold gDen
  linarith only [show 0 < (1+w)*exp x by positivity,show 0 < c*(c+w)*exp (-x) by positivity,hc]

theorem g_strict (hc : 0 < c) (hw : 0 ≤ w) (h : x < y) :
    g c w y - g c w x < y - x := by
  obtain ⟨r,_,he⟩ := exists_hasDerivAt_eq_slope (g c w) (dg c w) h
    (fun t _ => (g_diff hc hw t).continuousAt.continuousWithinAt) (fun t _ => g_diff hc hw t)
  exact (div_lt_one (sub_pos.mpr h)).mp (he ▸ dg_lt hc hw r)

theorem gDen_sub (c w x y : ℝ) :
    gDen c w x - gDen c w y =
      (exp x-exp y)*((1+w)-c*(c+w)*(exp (-x)*exp (-y))) := by
  unfold gDen
  simp only [exp_neg];field_simp;ring

theorem gDen_aux (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+w)-c*(c+w)*(exp (-x)*exp (-y)) ≥ 1-c*exp (-x) := by
  have ha := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr hy)) (exp_pos (-x)).le
  rw [mul_one] at ha
  have hb : c*exp (-x) ≤ 1 := (mul_le_of_le_one_left (exp_pos _).le hc1).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have ht := mul_le_mul (show c+w ≤ 1+w by linarith) (mul_le_mul_of_nonneg_left ha hc.le)
    (by positivity) (by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left hb hw]

theorem dg_anti (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hy : 0 ≤ y) (hx : y ≤ x) :
    dg c w x ≤ dg c w y := by
  apply div_le_div_of_nonneg_left (by positivity) (gDen_pos hc hw y)
  rw [← sub_nonneg,gDen_sub]
  exact mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hx))
    ((sub_nonneg.mpr ((mul_le_of_le_one_left (exp_pos _).le hc1).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (hy.trans hx))))).trans (gDen_aux hc hc1 hw (hy.trans hx) hy))

theorem g_slope (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hy : 0 ≤ y) (hx : y < x) :
    dg c w x * (x-y) ≤ g c w x - g c w y := by
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (g c w) (dg c w) hx
    (fun t _ => (g_diff hc hw t).continuousAt.continuousWithinAt) (fun t _ => g_diff hc hw t)
  exact (le_div_iff₀ (sub_pos.mpr hx)).mp ((dg_anti hc hc1 hw (hy.trans hr.1.le) hr.2.le).trans_eq he)

theorem g_half (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hx : 0 < x) :
    (dg c w x + dg c w (x/2)) * x ≤ 2 * g c w x := by
  have h₁ := g_slope hc hc1 hw le_rfl (half_pos hx)
  have h₂ := g_slope hc hc1 hw (half_pos hx).le (half_lt_self hx)
  rw [g_zero] at h₁
  linarith only [h₁,h₂]

end
end Bethe
