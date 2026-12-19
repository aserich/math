module

public import OddSpin.HeatParam
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # Space and variance derivatives of the heat kernel -/

variable {f u v : ℝ → ℝ} {s t : ℝ}

lemma space (hf : EG f) (hu : EG u) (hd : ∀ x, HasDerivAt f (u x) x) (t x : ℝ) :
    HasDerivAt (H t f) (H t u x) x := by
  refine expect_deriv (F := fun x z => f (x+√t*z)) (G := fun x z => u (x+√t*z))
    (hf.affine _ _) (hu.affine _ _).cont (hu.uniform_affine continuousAt_id continuousAt_const) ?_
  filter_upwards with r
  refine ⟨(hf.affine _ _).cont,fun z => ?_⟩
  simpa only [Function.comp_def,mul_one] using (hd (r+√t*z)).comp r
    ((hasDerivAt_id' r).add_const (√t*z))

lemma scale_deriv (hf : EG f) (hu : EG u) (hd : ∀ x, HasDerivAt f (u x) x) (r x : ℝ) :
    HasDerivAt (fun s => ∫ z, f (x+s*z) ∂normal 1) (∫ z, z*u (x+r*z) ∂normal 1) r := by
  refine expect_deriv (F := fun s z => f (x+s*z)) (G := fun s z => z*u (x+s*z))
    (hf.affine _ _) (eg_id.mul (hu.affine _ _)).cont ?_ ?_
  · obtain ⟨A,ha⟩ := hu.uniform_affine (continuousAt_const (x := r) (y := x)) continuousAt_id
    refine ⟨1+A,ha.mono fun s hs z => ?_⟩
    rw [abs_mul,← maj_mul]
    exact mul_le_mul (le_maj z) (hs z) (abs_nonneg _) (maj_pos _ _).le
  · filter_upwards with s
    refine ⟨(hf.affine _ _).cont,fun z => ?_⟩
    have h := (hd (x+s*z)).comp s (((hasDerivAt_id' s).mul_const z).const_add x)
    simpa only [Function.comp_def,one_mul,mul_comm (u _) z] using h

lemma scale_heat (hf : EG f) (hu : EG u) (hv : EG v)
    (h₁ : ∀ x, HasDerivAt f (u x) x) (h₂ : ∀ x, HasDerivAt u (v x) x)
    (r x : ℝ) :
    HasDerivAt (fun s => ∫ z, f (x+s*z) ∂normal 1)
      (r * ∫ z, v (x+r*z) ∂normal 1) r := by
  have hd (z) : HasDerivAt (fun t => u (x+r*t)) (r*v (x+r*z)) z := by
    have h := (h₂ (x+r*z)).comp z (((hasDerivAt_id' z).const_mul r).const_add x)
    simpa only [Function.comp_def,mul_one,mul_comm (v _) r] using h
  have h := stein (hu.affine x r) ((eg_const r).mul (hv.affine x r)) hd
  rw [integral_const_mul] at h
  rw [← h]
  exact scale_deriv hf hu h₁ _ _

theorem variance (hf : EG f) (hu : EG u) (hv : EG v)
    (h₁ : ∀ x, HasDerivAt f (u x) x) (h₂ : ∀ x, HasDerivAt u (v x) x)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => H s f x) (H t v x / 2) t := by
  have h := (scale_heat hf hu hv h₁ h₂ (√t) x).comp t (Real.hasDerivAt_sqrt ht.ne')
  change HasDerivAt (fun s => H s f x) (√t * H t v x * (1 / (2*√t))) t at h
  convert h using 1
  have hn : 0 < √t := sqrt_pos.mpr ht
  field_simp

lemma slope_witness (f f' : ℝ → ℝ) {x y : ℝ} (h : x ≠ y)
    (hd : ∀ z ∈ uIcc x y, HasDerivAt f (f' z) z) :
    ∃ z ∈ uIcc x y, f' z = slope f x y := by
  have hc : ContinuousOn f (uIcc x y) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [uIcc_of_le hl.le] at *
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f f' hl hc
      fun x hx => hd x (Ioo_subset_Icc_self hx)
    exact ⟨z,Ioo_subset_Icc_self hz,by rw [slope_def_field]; exact hz'⟩
  · rw [uIcc_comm,uIcc_of_le hl.le] at *
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f f' hl hc
      fun x hx => hd x (Ioo_subset_Icc_self hx)
    exact ⟨z,Ioo_subset_Icc_self hz,by rw [slope_comm,slope_def_field]; exact hz'⟩

end
end OddSpin.Heat
