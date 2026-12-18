module
public import Bethe.Viable

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


namespace Transform
variable {c w u : ℝ}

def alpha (c : ℝ) := (1-c)/(1+c)
def detect (c u : ℝ) := 1-exp (-alpha c*u)
def slopeDen (c w u : ℝ) := exp (-alpha c*(u-g c w u))*gDen c w u
def loss (c w u : ℝ) :=
  (1+w)*exp u-c*(c+w)*exp (-u) - alpha c*(gDen c w u - w*(1+c+w))

theorem alpha_pos (hc : 0 < c) (h1 : c < 1) : 0 < alpha c :=
  div_pos (sub_pos.mpr h1) (by positivity)

theorem loss_nn (hc : 0 < c) (hw : 0 ≤ w) (hu : 0 ≤ u) : 0 ≤ loss c w u := by
  have he : (1+c)*loss c w u = 2*c*((1+w)*(exp u-1)+(c+w)*(1-exp (-u))) := by
    unfold loss alpha gDen
    field_simp
    ring
  have hp := sub_nonneg.mpr (one_le_exp_iff.mpr hu)
  have hn := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+c by positivity)
  rw [he];positivity

theorem slope_diff (hc : 0 < c) (hw : 0 ≤ w) (u : ℝ) :
    HasDerivAt (slopeDen c w) (exp (-alpha c*(u-g c w u))*loss c w u) u := by
  have hf := (((hasDerivAt_id' u).sub (g_diff hc hw u)).const_mul (-alpha c)).exp
  have hg := ((((hasDerivAt_exp u).const_mul (1+w)).add
    (((hasDerivAt_id' u).neg.exp).const_mul (c*(c+w)))).add_const ((1+w)*(c+w)+c))
  have hd : HasDerivAt (gDen c w) ((1+w)*exp u+c*(c+w)*(exp (-u)* -1)) u := hg
  have he := hf.mul hd
  have ha := gDen_pos hc hw u
  convert he using 1
  · rfl
  unfold loss dg
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem slope_min (hc : 0 < c) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    (1+c+w)^2 ≤ slopeDen c w u := by
  have he : slopeDen c w 0 = (1+c+w)^2 := by simp [slopeDen,gDen];ring
  rw [← he]
  rcases hu.eq_or_lt with h|h
  · rw [h]
  obtain ⟨r,hr,hd⟩ := exists_hasDerivAt_eq_slope (slopeDen c w)
    (fun x => exp (-alpha c*(x-g c w x))*loss c w x) h
    (fun _ _ => (slope_diff hc hw _).continuousAt.continuousWithinAt)
    (fun _ _ => slope_diff hc hw _)
  have hp := mul_nonneg (exp_pos (-alpha c*(r-g c w r))).le (loss_nn hc hw hr.1.le)
  rw [hd,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hp
  exact sub_nonneg.mp hp

theorem derivative_le (hc : 0 < c) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    exp (-alpha c*g c w u) * dg c w u ≤ theta c w * exp (-alpha c*u) := by
  have hs := mul_le_mul_of_nonneg_left (slope_min hc hw hu)
    (show 0 ≤ w * exp (-alpha c*g c w u) by positivity)
  have he : exp (-alpha c*u) = exp (-alpha c*g c w u) * exp (-alpha c*(u-g c w u)) := by
    rw [← exp_add];congr 1;ring
  rw [dg,theta,he,mul_div_assoc',div_mul_eq_mul_div,div_le_div_iff₀ (gDen_pos hc hw _) (by positivity)]
  unfold slopeDen at hs
  linarith only [hs]

theorem detect_le (hc : 0 < c) (h1 : c < 1) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    detect c (g c w u) ≤ theta c w * detect c u := by
  let f x := theta c w * detect c x - detect c (g c w x)
  let d x := alpha c*(theta c w * exp (-alpha c*x) - exp (-alpha c*g c w x)*dg c w x)
  have hd (x) : HasDerivAt f (d x) x := by
    have H := ((((hasDerivAt_id' x).const_mul (-alpha c)).exp.const_sub 1).const_mul (theta c w)).sub
      (((g_diff hc hw x).const_mul (-alpha c)).exp.const_sub 1)
    convert H using 1
    · rfl
    unfold d
    ring
  have he : f 0 = 0 := by simp [f,detect]
  apply sub_nonneg.mp
  change 0 ≤ f u
  rw [← he]
  rcases hu.eq_or_lt with h|h
  · rw [h]
  obtain ⟨r,hr,hd'⟩ := exists_hasDerivAt_eq_slope f d h
    (fun _ _ => (hd _).continuousAt.continuousWithinAt) (fun _ _ => hd _)
  have hn : 0 ≤ d r := mul_nonneg (alpha_pos hc h1).le
    (sub_nonneg.mpr (derivative_le hc hw hr.1.le))
  rw [hd',le_div_iff₀ (sub_pos.mpr h),zero_mul] at hn
  exact sub_nonneg.mp hn

theorem detect_zero (hc : 0 < c) (h1 : c < 1) (hu : 0 ≤ u) (h : detect c u ≤ 0) : u = 0 := by
  have ha := alpha_pos hc h1
  have he := one_le_exp_iff.mp (sub_nonpos.mp h)
  nlinarith only [ha,hu,he]

end Transform
end
end Bethe
