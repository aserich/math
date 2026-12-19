module
public import OddSpin.WalkWeights

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Heat
noncomputable section
open Real Set OneStep


/-! # The log-moment heat recursion with a symmetric walk in place of a Gaussian -/

variable {a b c h t C : ℝ} {l : Leaf} {m : Coeff} {n : ℕ}

lemma shiftD {f u : ℝ → ℝ} (h : ∀ x, HasDerivAt f (u x) x) (x y : ℝ) :
    HasDerivAt (fun z => f (x+z)) (u (x+y)) y := by
  simpa only [Function.comp_def,mul_one] using (h (x+y)).comp y
    ((hasDerivAt_id' y).const_add x)

lemma leaf_zero (hb : ∀ z, |l.w z| ≤ C) (x : ℝ) :
    Three (fun y => l.F (x+y)) (fun y => l.u (x+y)) (fun y => l.v (x+y))
      (fun y => l.w (x+y)) C where
  ef := l.egF.shift x
  eu := l.egu.shift x
  ev := l.egv.shift x
  ew := l.egw.shift x
  df := shiftD l.dF x
  du := shiftD l.du x
  dv := shiftD l.dv x
  bound y := (hb _).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hb 0)) (one_le_cosh y))

lemma leaf_weight (hb : ∀ z, |l.w z| ≤ C) (m : Coeff) (x : ℝ) :
    Three (fun y => l.wt m (x+y)) (fun y => m*l.first m (x+y))
      (fun y => m*l.second m (x+y)) (fun y => m*l.third m (x+y))
      (2*m*(C+4)*l.wt m x) where
  ef := (l.egwt m).shift x
  eu := ((eg_const _).mul (l.eg1 m)).shift x
  ev := ((eg_const _).mul (l.eg2 m)).shift x
  ew := ((eg_const _).mul (l.eg3 m)).shift x
  df := shiftD (l.dw m) x
  du := fun z => (shiftD (l.d1 m) x z).const_mul _
  dv := fun z => (shiftD (l.d2 m) x z).const_mul _
  bound y := by
    have hp := l.third_bound 0 (x+y) m.property hb
    rw [Leaf.k3,Leaf.k0,H_zero,H_zero,abs_div,abs_of_pos (l.wt_pos _ _),
      div_le_iff₀ (l.wt_pos _ _)] at hp
    rw [abs_mul,abs_of_nonneg m.property.1]
    exact (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left
      (weight_shift l m x y) (by linarith [abs_nonneg (l.w 0),hb 0]))) m.property.1).trans_eq
      (by ring)

def dice (m h : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  if m=0 then walk h f n x else log (walk h (fun z => exp (m*f z)) n x)/m

lemma H_shift (t x : ℝ) (f : ℝ → ℝ) :
    H t (fun z => f (x+z)) 0 = H t f x := by simp [H]

theorem dice_error (hb : ∀ z, |l.w z| ≤ C) (m : Coeff) (x : ℝ)
    (hh : h ∈ Icc (0:ℝ) 1) (he : (n:ℝ)*h^2=t) :
    |dice m h n l.F x - (l.step m t).F x| ≤ t*(2*(C+4))*noiseCost*exp (t/2)*h := by
  have ht : 0 ≤ t := by rw [←he]; positivity
  have hc := noiseCost_nn
  have hh' := hh.1
  have h₀ : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  by_cases hz : (m:ℝ) = 0
  · have e := (leaf_zero hb x).clt hh he
    rw [walk_shift,add_zero,H_shift] at e
    rw [dice,ite_eq_left hz]
    change |walk h l.F n x-l.value m t x| ≤ _
    rw [Leaf.value,ite_eq_left hz]
    exact e.trans (by nlinarith only [mul_nonneg (show 0≤t*noiseCost*exp (t/2)*h by positivity) (show 0 ≤ C+8 by positivity)])
  have e := (leaf_weight hb m x).clt hh he
  rw [walk_shift,add_zero,H_shift] at e
  rw [dice,ite_eq_right hz,l.log_step _ hz,←sub_div,abs_div,abs_of_nonneg m.property.1]
  have hp := l.wt_pos m x
  have h₁ := (log_distance hp (wwt_lower l m h n x) (hwt_lower l m t x)).trans e
  apply (div_le_iff₀ (lt_of_le_of_ne m.property.1 (Ne.symm hz))).mpr
  apply (mul_le_mul_iff_left₀ hp).mp
  exact h₁.trans_eq (by ring)


end
end OddSpin.Heat
