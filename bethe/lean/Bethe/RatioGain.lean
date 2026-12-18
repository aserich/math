module
public import Bethe.ResponseGain
@[expose] public section
namespace Bethe.Gain
noncomputable section
open Finset Real
open scoped Classical
variable {c w W t x y z r u σ : ℝ}

theorem chord_mid (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hr : UnitProb r) :
    2*r*(1-r)*(g c w (y/2)-g c w y/2) ≤ g c w (r*y) - r*g c w y := by
  obtain ⟨h0,h1⟩ := hr
  have h := chord hc hc1 hw (le_refl 0) hy (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [g_zero,show 1/2 * 0 + 1/2 * y = y/2 by ring] at h
  have hn : 0 ≤ g c w (y/2)-g c w y/2 := by linarith
  rcases le_total (2*r) 1 with hl|hl
  · have he := chord hc hc1 hw (le_refl 0) (by positivity : 0 ≤ y/2)
      (sub_nonneg.mpr hl) (by positivity : 0 ≤ 2*r) (by ring)
    rw [g_zero,show (1-2*r)*0+2*r*(y/2) = r*y by ring] at he
    linarith only [he,mul_nonneg (sq_nonneg r) hn]
  have he := chord hc hc1 hw (by positivity : 0 ≤ y/2) hy
    (by linarith : 0 ≤ 2*(1-r)) (sub_nonneg.mpr hl) (by ring)
  rw [show 2*(1-r)*(y/2)+(2*r-1)*y=r*y by ring] at he
  linarith only [he,mul_nonneg (sq_nonneg (1-r)) hn]

theorem advantage (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hu : UnitProb u) (hs : 0 < σ)
    (hsq : σ^2 ≤ t) (hcu : ¬c<1 → σ^3 ≤ t^2)
    (hy : 0 ≤ y) (hx : u^2*y+(1-u^2)*t ≤ x) :
    strength c W * (σ*u) * g c w y * (1-u^2) ≤ g c w x - u^2*g c w y := by
  have hW := hw.trans hw'
  obtain ⟨hu0,hu1⟩ := hu
  have h1 : u^2 ≤ 1 := by nlinarith
  have h2 := sub_nonneg.mpr h1
  by_cases hv : σ*u*g c w y ≤ t*w
  · have h := chord hc hc1 hw hy ht.le (sq_nonneg u) h2 (by ring)
    linarith only [h,mul_le_mul_of_nonneg_right (field_gain hc hc1 hw hw' ht ht' hv) h2,
      g_mono hc hw hx]
  obtain ⟨h0,hm⟩ := ceiling hc hc1 hw hy
  have hw0 : 0 < w := by
    apply hw.lt_of_ne
    rintro h; apply hv; rw [← h,g_null];simp
  have h3 : t < σ*u := by
    exact (mul_lt_mul_iff_left₀ hw0).mp ((lt_of_not_ge hv).trans_le
      (mul_le_mul_of_nonneg_left hm (by positivity)))
  have h4 : t < σ*u*y := by
    apply (mul_lt_mul_iff_left₀ hw0).mp
    linarith only [lt_of_not_ge hv,mul_le_mul_of_nonneg_left h0
      (by positivity : 0 ≤ σ*u)]
  have hsu := ht.trans h3
  let v := t/(σ*u)
  have hv0 : 0 < v := div_pos ht hsu
  have hv1 : v ≤ 1 := (div_le_one hsu).mpr h3.le
  have hvy : v ≤ y := (div_le_iff₀ hsu).mpr (by linarith)
  have he : t = σ*u*v := (mul_div_cancel₀ _ hsu.ne').symm
  have hc' : 4*strength c W * σ ≤ u * rate c W (v/2) := by
    have hsp := (speed_pos c hW).le
    have ha : strength c W ≤ speed c W / 16 := min_le_left ..
    unfold rate
    split
    · have hk : σ ≤ u*v := by
        apply (mul_le_mul_iff_right₀ hs).mp
        linarith only [he,hsq]
      linarith only [mul_le_mul_of_nonneg_left hk hsp,
        mul_le_mul_of_nonneg_right ha hs.le,mul_nonneg hsp hs.le]
    next hn =>
      have hk : σ ≤ u*v^2 := by
        apply (mul_le_mul_iff_right₀ (pow_pos hs 2)).mp
        have h5 := hcu hn
        rw [he] at h5
        linarith only [h5,mul_le_mul_of_nonneg_left (show u^2 ≤ u by nlinarith)
          (by positivity : 0 ≤ σ^2*v^2)]
      linarith only [mul_le_mul_of_nonneg_left hk hsp,mul_le_mul_of_nonneg_right ha hs.le]
  have hM := midpoint hc hc1 hw hw' hv0 hv1 hvy
  have hL := mul_le_mul_of_nonneg_right hc' (g_nn hc hw hy)
  have h6 := g_mono hc hw ((le_add_of_nonneg_right (mul_nonneg h2 ht.le)).trans hx)
  linarith only [h6,chord_mid hc hc1 hw hy (show UnitProb (u^2) from ⟨sq_nonneg _,h1⟩),
    mul_le_mul_of_nonneg_left hM (mul_nonneg (sq_nonneg u) h2),
    mul_le_mul_of_nonneg_left hL (mul_nonneg hu0 h2)]

def factor (c W : ℝ) := strength c W / 4

theorem contract (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hu : UnitProb u) (hs : 0 < σ)
    (hsq : σ^2 ≤ t) (hcu : ¬c<1 → σ^3 ≤ t^2)
    (hy : 0 ≤ y) (hx : u^2*y+(1-u^2)*t ≤ x) :
    (u + factor c W * σ * (1-u))^2 * g c w y ≤ g c w x := by
  obtain ⟨hu0,hu1⟩ := hu
  have hu2 : u^2 ≤ 1 := by nlinarith
  have hn := g_nn hc hw hy
  have h := advantage hc hc1 hw hw' ht ht' ⟨hu0,hu1⟩ hs hsq hcu hy hx
  have hh := (chord hc hc1 hw hy ht.le (sq_nonneg u) (sub_nonneg.mpr hu2) (by ring)).trans
    (g_mono hc hw hx)
  have hh' := field_gain hc hc1 hw hw' ht ht' (mul_le_mul hsq (ceiling hc hc1 hw hy).2 hn ht.le)
  have hb := strength_bounds c (hw.trans hw')
  have ha : (u + factor c W * σ * (1-u))^2 ≤
      u^2 + strength c W * (σ*u) * (1-u^2)/2 + strength c W * σ^2 * (1-u^2)/2 := by
    unfold factor
    have k := mul_le_mul_of_nonneg_right (show (strength c W)^2 ≤ strength c W by
      nlinarith only [hb.1,hb.2]) (sq_nonneg (σ*(1-u)))
    linarith only [k,mul_nonneg (show 0 ≤ strength c W * σ * u^2 by have := hb.1; positivity)
      (sub_nonneg.mpr hu1),mul_le_mul_of_nonneg_left
        (show (1-u)^2 ≤ 8*(1-u^2) by nlinarith)
        (mul_nonneg hb.1.le (sq_nonneg σ))]
  linarith only [mul_le_mul_of_nonneg_right ha hn,h,hh,
    mul_le_mul_of_nonneg_right hh' (sub_nonneg.mpr hu2)]
end
end Bethe.Gain
