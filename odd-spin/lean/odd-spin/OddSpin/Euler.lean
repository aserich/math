module
public import OddSpin.Terminal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Heat
noncomputable section
open Real Set OneStep


/-! # A weighted Taylor inequality for the two-point heat approximation -/

structure Three (f u v w : ℝ → ℝ) (C : ℝ) : Prop where
  ef : EG f
  eu : EG u
  ev : EG v
  ew : EG w
  df : ∀ x, HasDerivAt f (u x) x
  du : ∀ x, HasDerivAt u (v x) x
  dv : ∀ x, HasDerivAt v (w x) x
  bound : ∀ x, |w x| ≤ C*cosh x

variable {f u v w : ℝ → ℝ} {C h t : ℝ}

lemma Three.nn (hf : Three f u v w C) : 0 ≤ C :=
  by simpa using (abs_nonneg _).trans (hf.bound 0)

lemma Three.heat (hf : Three f u v w C) (ht : 0 ≤ t) :
    Three (H t f) (H t u) (H t v) (H t w) (C*exp (t/2)) where
  ef := hf.ef.heat _
  eu := hf.eu.heat _
  ev := hf.ev.heat _
  ew := hf.ew.heat _
  df := space hf.ef hf.eu hf.df _
  du := space hf.eu hf.ev hf.du _
  dv := space hf.ev hf.ew hf.dv _
  bound x := by
    rw [mul_assoc,← H_cosh ht,←H_mul]
    refine abs_le.mpr ⟨?_,H_mono _ _ hf.ew ((eg_const _).mul egcosh)
      (fun y => (le_abs_self _).trans (hf.bound y))⟩
    rw [←neg_one_mul,←H_mul]
    exact H_mono _ _ ((eg_const _).mul ((eg_const _).mul egcosh)) hf.ew
      (fun y => by rw [neg_one_mul]; exact (abs_le.mp (hf.bound y)).1)

lemma along {x y : ℝ} (hd : ∀ z, HasDerivAt f (u z) z) (hC : 0 ≤ C)
    (hb : ∀ z ∈ uIcc x y, |u z| ≤ C) (z : ℝ) (h : z ∈ uIcc x y) :
    |f z-f x| ≤ C*|y-x| := by
  have hb' : |f z-f x| ≤ C*|z-x| := by
    by_cases he : x=z
    · simp [he]
    obtain ⟨r,hr,hs⟩ := slope_witness f u he (fun a _ => hd a)
    rw [slope_def_field] at hs
    have hh := hb r (uIcc_subset_uIcc_left h hr)
    rw [hs,abs_div] at hh
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he)))).mp hh
  refine hb'.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa only [Real.dist_eq] using between_dist h

lemma exp_abs_cosh (x : ℝ) : exp |x| ≤ 2*cosh x := by
  rw [cosh_eq]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; linarith [exp_pos (-x)]
  · rw [abs_of_nonpos hx]; linarith [exp_pos x]

lemma cosh_shift {x y z : ℝ} (hz : z ∈ uIcc x y) :
    cosh z ≤ cosh x * exp |y-x| := by
  have h : |z-x| ≤ |y-x| := by simpa only [Real.dist_eq] using between_dist hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hu := exp_le_exp.mpr (show z ≤ x+|y-x| by linarith)
  have hl := exp_le_exp.mpr (show -z ≤ -x+|y-x| by linarith)
  rw [exp_add] at hu hl
  rw [cosh_eq,cosh_eq]; linarith

def poly2 (a b d z : ℝ) := a+b*z+d*z^2/2

lemma Three.taylor (hf : Three f u v w C) (x y : ℝ) :
    |f (x+y)-poly2 (f x) (u x) (v x) y| ≤ C*cosh x*exp |y| *|y|^3 := by
  have hc := hf.nn
  have hx := cosh_pos x
  let B := C*cosh x*exp |y|
  have hB : 0 ≤ B := by unfold B; positivity
  have h₀ : x+y-x = y := by ring
  have hv (z : ℝ) (hz : z ∈ uIcc x (x+y)) : |v z - v x| ≤ B*|y| := by
    rw [← h₀]
    refine along hf.dv hB ?_ z hz
    intro a ha
    refine (hf.bound a).trans ?_
    rw [show B=C*(cosh x*exp |y|) by unfold B; ring]
    exact mul_le_mul_of_nonneg_left (by simpa only [h₀] using cosh_shift ha) hc
  let G := fun z => u z - v x*(z-x)
  have dG (z) : HasDerivAt G (v z - v x) z := by
    convert (hf.du z).sub (((hasDerivAt_id' z).sub_const x).const_mul (v x)) using 1
    ring
  let F := fun z => f z - (u x*(z-x)+v x*(z-x)^2/2)
  have dF (z) : HasDerivAt F (G z-u x) z := by
    have hd := (hasDerivAt_id' z).sub_const x
    convert (hf.df z).sub ((hd.const_mul (u x)).add (((hd.pow 2).const_mul (v x)).div_const 2)) using 1
    unfold G; ring
  have hu (z : ℝ) (hz : z ∈ uIcc x (x+y)) :
      |G z-u x| ≤ B*|y| *|y| := by
    have he := along dG (mul_nonneg hB (abs_nonneg _)) hv z hz
    rwa [h₀, show G x = u x by simp [G]] at he
  have he := along dF (show 0 ≤ B*|y| *|y| by positivity) hu (x+y) right_mem_uIcc
  have eq : F (x+y)-F x=f (x+y)-poly2 (f x) (u x) (v x) y := by unfold F poly2; ring
  rw [h₀,eq] at he
  exact he.trans_eq (by unfold B; ring)


end
end OddSpin.Heat
