module

public import OddSpin.Comparison
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# Joint convexity of the value in field and coefficient

Take the difference of the three backward equations with the same
noise direction (1,1). The nonlinear terms become bounded drift
times the two partial derivatives, with no error.
-/

def combine (r s : ℝ) (l k j : Leaf) :=
  ∀ x y, j.F (r*x+s*y) ≤ r*l.F x + s*k.F y

namespace Joint

variable {r s : ℝ} {m n h : Coeff} {l k j : Leaf}

lemma terminal_combine (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1) (l : Leaf) :
    combine r s l l l := by
  have hu : Monotone l.u := monotone_of_hasDerivAt_nonneg l.du l.bp
  have h : ConvexOn ℝ univ l.F := Monotone.convexOn_univ_of_deriv
    (fun x => (l.dF x).differentiableAt) (by
      rw [show deriv l.F = l.u from funext fun x => (l.dF x).deriv]; exact hu)
  exact fun x y => h.2 (mem_univ x) (mem_univ y) hr hs hrs

def W (r s : ℝ) (l k j : Leaf) (m n h : Coeff) (b : ℝ) : Field :=
  fun t x y => r*(l.path m b t).F x + s*(k.path n b t).F y -
    (j.path h b t).F (r*x+s*y)

lemma continuous_W (r s : ℝ) (l k j : Leaf) (m n h : Coeff) (b : ℝ) :
    Cts (W r s l k j m n h b) :=
  ((continuous_const.mul (l.cont_path _ _ continuous_fst continuous_snd.fst)).add
    (continuous_const.mul (k.cont_path _ _ continuous_fst continuous_snd.snd))).sub
    (j.cont_path _ _ continuous_fst ((continuous_const.mul continuous_snd.fst).add
      (continuous_const.mul continuous_snd.snd)))

lemma lipschitz (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
    (l k j : Leaf) (x y : ℝ) :
    r*l.F 0 + s*k.F 0 - j.F (r*0+s*0) -
      (r*l.F x + s*k.F y - j.F (r*x+s*y)) ≤ 2*|x|+2*|y| := by
  have hx := (le_abs_self _).trans (l.lip 0 x)
  have hy := (le_abs_self _).trans (k.lip 0 y)
  have hz := (le_abs_self _).trans (j.lip (r*x+s*y) (r*0+s*0))
  have ha := abs_add_le (r*x) (s*y)
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] at ha
  simp only [zero_sub,abs_neg,mul_zero,add_zero,sub_zero] at hx hy hz ⊢
  linarith [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
    mul_le_mul_of_nonneg_right (show r ≤ 1 by linarith) (abs_nonneg x),
    mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) (abs_nonneg y)]

lemma grad {m : Coeff} (l j : Leaf) (x z : ℝ) :
    |m.val*(l.u x+j.u z)/2| ≤ 1 := by
  rw [abs_div,abs_mul,abs_of_nonneg m.property.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul m.property.2
    ((abs_add_le _ _).trans (add_le_add (l.bu x) (j.bu z))) (abs_nonneg _) zero_le_one
  linarith

lemma jet {t b : ℝ} (ht : t < b) (hrs : r+s=1) (x y : ℝ) :
    let L := l.path m b t
    let K := k.path n b t
    let J := j.path h b t
    let z := r*x+s*y
    Jet (W r s l k j m n h b) t x y
      (r*(-(L.v x + m.val*L.u x^2)/2)+s*(-(K.v y+n.val*K.u y^2)/2) -
        (-(J.v z+h.val*J.u z^2)/2))
      (r*L.u x-J.u z*r) (s*K.u y-J.u z*s)
      (r*L.v x+s*K.v y-J.v z) := by
  intro L K J z
  refine ⟨((l.path_F m b ht x).const_mul r |>.add ((k.path_F n b ht y).const_mul s)).sub
    (j.path_F h b ht z),?_,?_,fun w => r*L.u (x+w)+s*K.u (y+w)-J.u (z+w),fun w => ?_,?_⟩
  · convert (((L.dF x).const_mul r).add_const (s*K.F y)).sub
      ((J.dF z).comp x (((hasDerivAt_id' x).const_mul r).add_const (s*y))) using 1
    · rfl
    ring
  · convert (((K.dF y).const_mul s).const_add (r*L.F x)).sub
      ((J.dF z).comp y (((hasDerivAt_id' y).const_mul s).const_add (r*x))) using 1
    · rfl
    ring
  · convert (((L.dF (x+w)).comp w ((hasDerivAt_id' w).const_add x)).const_mul r |>.add
      (((K.dF (y+w)).comp w ((hasDerivAt_id' w).const_add y)).const_mul s)).sub
      ((J.dF (z+w)).comp w ((hasDerivAt_id' w).const_add z)) using 1
    · funext u
      simp only [W,Function.comp_apply,Pi.sub_apply,Pi.add_apply]
      rw [show r*(x+u)+s*(y+u)=z+u by unfold z; linarith [congrArg (·*u) hrs]]
    ring
  · have ha (p : Leaf) (x : ℝ) : HasDerivAt (fun w => p.u (x+w)) (p.v x) 0 := by
      simpa only [add_zero,Function.comp_def,mul_one] using
        (p.du (x+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
    exact (((ha L x).const_mul r).add ((ha K y).const_mul s)).sub (ha J z)

theorem step (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
    (hh : h.val = r*m.val+s*n.val) (hc : combine r s l k j) {b : ℝ} (hb : 0 ≤ b) :
    combine r s (l.step m b) (k.step n b) (j.step h b) := by
  have hw := continuous_W r s l k j m n h b
  have hg := bound_of_lip hb hw (fun _ _ x y => lipschitz hr hs hrs _ _ _ x y)
  have hd (t : ℝ) (ht : t ∈ Ico 0 b) (x y : ℝ) :
      supersolution (W r s l k j m n h b) t x y := by
    refine ⟨_,_,_,_,_,_,jet ht.2 hrs x y,grad (m:=m) (l.path m b t) (j.path h b t) x (r*x+s*y),
      grad (m:=n) (k.path n b t) (j.path h b t) y (r*x+s*y),le_of_eq ?_⟩
    generalize (j.path h b t) = J
    rw [hh]
    ring
  have hf (x y : ℝ) : 0 ≤ W r s l k j m n h b b x y := by
    simpa [W] using sub_nonneg.mpr (hc x y)
  intro x y
  have h0 := comparison hw hg (fun t ht x y _ => hd t ht x y) hf 0 ⟨le_rfl,hb⟩ x y
  simpa only [W,Leaf.path,sub_zero,sub_nonneg] using h0

end Joint
end
end OddSpin.Heat
