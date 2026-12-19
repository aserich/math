module
public import OddSpin.TestRule
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Backwards log means and the forward change of law -/

variable {X Y : Type} {ms : List ℝ} {m t : ℝ} {V F : ℝ → X → ℝ}
  {v f : X → ℝ}

lemma avgD (P : Law X) (h : ∀ x, HasDerivAt (fun s => V s x) (v x) t) :
    HasDerivAt (fun s => P.avg (V s)) (P.avg v) t :=
  HasDerivAt.fun_sum fun i _ => (h (P.val i)).const_mul (P.w i)

def norm (P : Law X) (m : ℝ) (v : X → ℝ) := P.avg fun x => Real.exp (m*v x)

lemma norm_pos (P : Law X) (m : ℝ) (v : X → ℝ) : 0 < norm P m v :=
  P.positive_avg (fun _ => Real.exp_pos _)

def weighted (P : Law X) (m : ℝ) (v : X → ℝ) :=
  P.tilt (fun x => Real.exp (m*v x)) fun _ => Real.exp_pos _

def free (P : Law X) (m : ℝ) (v : X → ℝ) :=
  if m=0 then P.avg v else Real.log (norm P m v) / m

lemma weighted_eq (P : Law X) (m : ℝ) (v f : X → ℝ) :
    (weighted P m v).avg f = P.avg (fun x => Real.exp (m*v x) * f x) / norm P m v :=
  Law.tilt_avg .. 

lemma wD (P : Law X) (m : ℝ) (h : ∀ x, HasDerivAt (fun s => V s x) (v x) t) :
    HasDerivAt (fun s => norm P m (V s))
      (m * P.avg (fun x => Real.exp (m*V t x) * v x)) t := by
  unfold norm
  rw [← Law.scale]
  apply avgD P (V:=fun s x => Real.exp (m*V s x))
  intro x
  convert ((h x).const_mul m).exp using 1
  ring

lemma freeD (P : Law X) (m : ℝ) (h : ∀ x, HasDerivAt (fun s => V s x) (v x) t) :
    HasDerivAt (fun s => free P m (V s)) ((weighted P m (V t)).avg v) t := by
  rw [weighted_eq]
  by_cases hm : m=0
  · subst m
    simpa [free,norm] using avgD P h
  simp only [free,ite_eq_right hm]
  convert (((wD P m h).log (norm_pos ..).ne').div_const m) using 1
  field_simp

lemma weightedD (P : Law X) (m : ℝ)
    (h : ∀ x, HasDerivAt (fun s => V s x) (v x) t)
    (hf : ∀ x, HasDerivAt (fun s => F s x) (f x) t) :
    HasDerivAt (fun s => (weighted P m (V s)).avg (F s))
      ((weighted P m (V t)).avg (fun x => f x + m * v x * F t x)
        - m * (weighted P m (V t)).avg v * (weighted P m (V t)).avg (F t)) t := by
  simp only [weighted_eq]
  have hq := norm_pos P m (V t)
  let g := fun x => Real.exp (m*V t x) * (f x + m*v x*F t x)
  have hp : HasDerivAt (fun s => P.avg (fun x => Real.exp (m*V s x)*F s x)) (P.avg g) t := by
    apply avgD P (V:=fun s x => Real.exp (m*V s x)*F s x)
    intro x
    convert (((h x).const_mul m).exp.mul (hf x)) using 1
    dsimp [g]; ring
  convert hp.div (wD P m h) hq.ne' using 1
  dsimp only [g]; field_simp

def score : {ms : List ℝ} → Tower X ms → (X → ℝ) → ℝ
  | [],x,v => v (atom x)
  | m::_,x,v => free (kids x) m fun y => score y v

def changed : {ms : List ℝ} → Tower X ms → (X → ℝ) → Tower X ms
  | [],x,_ => x
  | m::_,x,v => node m ((weighted (kids x) m (fun a => score a v)).map (fun a => changed a v))

lemma scoreD (x : Tower X ms) (h : ∀ x, HasDerivAt (fun s => V s x) (v x) t) :
    HasDerivAt (fun s => score x (V s)) (mean (changed x (V t)) v) t := by
  induction ms with
  | nil => exact h _
  | cons m ms ih =>
    simp only [score,changed,mean,kids_node,Law.map_avg]
    exact freeD (kids x) m (V:=fun s a => score a (V s)) (v:=fun a =>
      mean (changed a (V t)) v) ih


end
end OddSpin.Layer
