module
public import OddSpin.CompoundTilt

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Disintegration at the terminal (thermal) exponent -/
open OneStep
variable {X : Type} {t : ℝ} {ms : List ℝ}

def coin (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (x y : X) : Law X where
  n := 2
  positive := by decide
  w i := (if i=0 then p else q)/(p+q)
  pos i := div_pos (by split <;> assumption) (add_pos hp hq)
  total := by simp [Fin.sum_univ_two,← add_div,div_self (add_pos hp hq).ne']
  val i := if i=0 then x else y

lemma coin_avg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (x y : X) (f : X → ℝ) :
    (coin p q hp hq x y).avg f = (p*f x+q*f y)/(p+q) := by
  unfold Law.avg
  change ∑ i : Fin 2, ((if i=0 then p else q)/(p+q))*f (if i=0 then x else y) = _
  simp [Fin.sum_univ_two]; ring

def thermal (w : Weight) : Spin [1] :=
  node 1 (coin w.up w.dn w.pos_up w.pos_dn (leaf false) (leaf true)).canon

lemma thermal_avg (w : Weight) (f : Tower Bool [] → ℝ) :
    (kids (thermal w)).avg f = (w.up * f (leaf false)+w.dn * f (leaf true))/(w.up+w.dn) := by
  rw [thermal,kids_node,Law.canon_avg,coin_avg]

def pol (x : Spin [1]) := mean x sign
lemma pol_abs (x : Spin [1]) : |pol x| ≤ 1 :=
  avg_le (kids x) (g:=fun u => sign (atom u)) fun _ => le_of_eq (abs_sign _)

def field (h : |t|<1) (x : Spin [1]) : Weight where
  up := 1+t*pol x
  dn := 1-t*pol x
  pos_up := by
    have hp := (abs_lt.mp (show |t*pol x| < 1 by rw [abs_mul]; nlinarith [pol_abs x, abs_nonneg t])).1
    linarith
  pos_dn := by
    have hp := (abs_lt.mp (show |t*pol x| < 1 by rw [abs_mul]; nlinarith [pol_abs x, abs_nonneg t])).2
    linarith

def countScore (x : Weight) (y : Spin [1]) (t : ℝ) :=
  norm (kids (joint (thermal x) y)) 1 fun a => score a (increment spinCoupling t)

lemma exp_pay (h : |t| < 1) (x : Weight) (y : Spin [1]) (f : Tower Bool [] → ℝ) :
    (kids (joint (thermal x) y)).avg
        (fun z => Real.exp (1 * score z (increment spinCoupling t)) *
          f (replace Prod.fst (changed z (increment spinCoupling t)))) =
       let w : Weight := fuse [] x (field h y)
       (w.up * f (leaf false) + w.dn * f (leaf true))/(x.up+x.dn) := by
  have hn (z : Bool × Bool) : 0 < 1 + t*spinCoupling z := by
    have hp := (abs_lt.mp (show |t*spinCoupling z| < 1 by
      rw [abs_mul]; nlinarith [spinBound z, abs_nonneg t])).1
    linarith
  simp only [joint,link,kids_node,Law.raw_avg,thermal_avg,score,increment,
    one_mul,Real.exp_log (hn _),replace,changed,atom_leaf]
  simp only [spinCoupling,show sign false = 1 from rfl,show sign true = -1 from rfl,mul_add,add_mul,one_mul,neg_one_mul,
    Law.add,Law.const, mul_neg, mul_right_comm _ _ (f _)]
  simp only [←neg_mul,←mul_assoc,Law.scale,pol,mean,field,fuse]
  simp only [mul_right_comm _ _ (f _), Law.scale]
  ring



lemma count_eq (h : |t|<1) (x : Weight) (y : Spin [1]) :
    countScore x y t = Kernel.mass (fuse [] x (field h y))/Kernel.mass x := by
  have H := exp_pay h x y (fun _ => 1)
  simp only [mul_one] at H
  change countScore x y t = _ at H
  rw [H]
  have hx := add_pos x.pos_up x.pos_dn
  simp [Kernel.mass]; field_simp

lemma thermal_cost (h : |t|<1) (x : Weight) (y : Spin [1]) :
    Real.log (Kernel.mass (fuse [] x (field h y))) =
    Real.log (Kernel.mass x) + score (joint (thermal x) y) (increment spinCoupling t) := by
  rw [score,free,ite_eq_right one_ne_zero,div_one]
  change _ = _ + Real.log (countScore x y t)
  rw [count_eq h,Real.log_div (Kernel.mass_pos _).ne' (Kernel.mass_pos _).ne']
  ring

lemma thermal_post (h : |t|<1) (x : Weight) (y : Spin [1]) :
    thermal (fuse [] x (field h y)) =
      replace Prod.fst (changed (joint (thermal x) y) (increment spinCoupling t)) := by
  rw [changed,replace,kids_node]
  refine congrArg (node (X:=Bool) (ms:=[]) 1) (Law.eq (by simp) (by simp) fun f => ?_)
  rw [Law.map_avg,Law.map_avg,weighted_eq,exp_pay h]
  rw [←countScore, count_eq h]
  rw [Law.canon_avg,coin_avg]
  dsimp only [Kernel.mass]
  have hx := add_pos x.pos_up x.pos_dn
  have hw := add_pos (fuse [] x (field h y)).pos_up (fuse [] x (field h y)).pos_dn
  field_simp

end
end OddSpin.Layer
