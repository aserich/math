module
public import Bethe.PaperFinite

@[expose] public section
namespace Bethe.Gain
noncomputable section
open Finset Real
open scoped Classical
variable {c w W t x y z r a b : ℝ}

theorem tangent (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g c w y ≤ g c w x + dg c w x * (y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (g c w) (dg c w) h
      (fun u _ => (g_diff hc hw u).continuousAt.continuousWithinAt) (fun u _ => g_diff hc hw u)
    have hu := dg_anti hc hc1 hw hx hs.1.le
    rw [he,div_le_iff₀ (sub_pos.mpr h)] at hu
    linarith
  · simp [h]
  linarith only [g_slope hc hc1 hw hy h]

theorem chord (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*g c w x + b*g c w y ≤ g c w (a*x+b*y) := by
  have hz : 0 ≤ a*x+b*y := by positivity
  have h := add_le_add (mul_le_mul_of_nonneg_left (tangent hc hc1 hw hz hx) ha)
    (mul_le_mul_of_nonneg_left (tangent hc hc1 hw hz hy) hb)
  refine h.trans_eq ?_
  generalize g c w (a*x+b*y) = G
  generalize dg c w (a*x+b*y) = D
  rw [show b=1-a by linarith]; ring

theorem ceiling (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hy : 0 ≤ y) :
    g c w y ≤ w*y ∧ g c w y ≤ w := by
  have hh := tangent hc hc1 hw (le_refl 0) hy
  rw [g_zero,zero_add,sub_zero] at hh
  have hd : dg c w 0 ≤ w := by
    rw [dg,div_le_iff₀ (gDen_pos hc hw _)]
    apply mul_le_mul_of_nonneg_left _ hw
    simp only [gDen,neg_zero,exp_zero,mul_one]
    nlinarith
  exact ⟨hh.trans (mul_le_mul_of_nonneg_right hd hy),
    (g_le hc hw y).trans (by linarith only [log_le_sub_one_of_pos (show 0 < 1+w by positivity)])⟩

theorem g_floor (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) :
    t*w ≤ 4*(2+W)*g c w t := by
  have hn := g_nn hc hw ht.le
  have hb := mul_le_mul_of_nonneg_right (exp_gap ht ht' (half_le_self ht.le)) (exp_pos t).le
  rw [sub_mul,one_mul,← exp_add,neg_add_cancel,exp_zero] at hb
  have hh := mul_le_mul_of_nonneg_right hw' (exp_pos t).le
  have ha := (mul_le_mul_of_nonneg_left hb hw).trans ((g_ratio_lower hc hw t).trans
    (mul_le_mul_of_nonneg_left (show (1+w)*exp t+c ≤ (2+W)*exp t by
      linarith only [one_le_exp_iff.mpr ht.le,hc1,hh]) hn))
  apply le_of_mul_le_mul_right _ (exp_pos t)
  linarith only [ha]

def strength (c W : ℝ) := min (speed c W / 16) (1/(4*(2+W)))

theorem strength_bounds (c : ℝ) (hW : 0 ≤ W) :
    0 < strength c W ∧ strength c W ≤ 1 := by
  have h := speed_pos c hW
  exact ⟨lt_min (by positivity) (by positivity),
    (min_le_right ..).trans ((div_le_one (by positivity)).mpr (by linarith))⟩

theorem field_gain (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) {v : ℝ} (hv : v*g c w y ≤ t*w) :
    strength c W * v*g c w y ≤ g c w t := by
  rw [mul_assoc]
  have hW := hw.trans hw'
  refine (mul_le_mul_of_nonneg_left hv (strength_bounds c hW).1.le).trans
    ((mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity : 0 ≤ t*w)).trans ?_)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm (g c w t)]
  exact g_floor hc hc1 hw hw' ht ht'

theorem midpoint (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hy : t ≤ y) :
    rate c W (t/2) * g c w y ≤ 8*(g c w (y/2) - g c w y/2) := by
  have hp := ht.trans_le hy
  have hz := half_pos hp
  have he := g_elastic hc hc1 hw hw' (half_pos ht) (by linarith : t/2 ≤ 1) (by linarith : t/2 ≤ y/2)
  have ha := tangent hc hc1 hw hz.le hp.le
  rw [show y-y/2=y/2 by ring] at ha
  let u := rate c W (t/2)
  have hW := hw.trans hw'
  have hu : 0 < u := rate_pos c hW (half_pos ht)
  have hu' : u ≤ 1 := by
    have ht2 : (t/2)^2 ≤ 1 := by nlinarith
    unfold u rate speed
    split <;> rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] <;> nlinarith
  have hs : exp (-u) ≤ 1-u/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_right (add_one_le_exp u)
      (by linarith : 0 ≤ 1-u/2),mul_le_mul_of_nonneg_left hu' hu.le]
  have hj := g_nn hc hw hz.le
  have hl := he.trans (mul_le_mul_of_nonneg_right hs hj)
  have hk : g c w y ≤ 2*g c w (y/2) := by linarith only [hl,ha,mul_nonneg hu.le hj]
  change u * _ ≤ _
  linarith only [hl,ha,mul_le_mul_of_nonneg_left hk hu.le]

end
end Bethe.Gain
