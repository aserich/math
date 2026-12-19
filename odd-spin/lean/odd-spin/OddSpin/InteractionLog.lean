module
public import OddSpin.WeakInsertion
public import OddSpin.TailBound

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Single-insertion logarithm, including the coupling normalization -/

open Moment OneStep Set
variable {ms : List ℝ} {a b : ℝ}

lemma Tiny.tail (h : Tiny a) : Moment.Small a := ⟨h.1,by linarith [h.2]⟩

def spinCoupling (z : Bool × Bool) := sign z.1 * sign z.2

lemma spinBound (z : Bool × Bool) : |spinCoupling z| ≤ 1 := by
  simp [spinCoupling,abs_mul]

lemma joint_moment (x y : Spin ms) (n : ℕ) (T : Shape) :
    moment (joint x y) spinCoupling n T = moment x sign n T * moment y sign n T :=
  test_link x y Prod.mk T (Finset.range n) (fun _ => sign) (fun _ => sign)
    (fun _ => spinCoupling) (fun _ _ _ _ => rfl)

lemma joint_power (x y : Spin ms) (i : ℕ) :
    power (joint x y) spinCoupling (degree i) = slotProd (vec x) (vec y) i := by
  rw [raw_slot (vec_cube x) (vec_cube y)]
  refine integral_congr_ae ?_
  filter_upwards [valid_ae (degree i)] with T h
  rw [joint_moment,vec,vec,coord_raw _ _ _ h,coord_raw _ _ _ h]

lemma insert_log (x y : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) :
    signedLog (joint x y) spinCoupling a =
      -(a^2/2) * Moment.dot a (vec x) (vec y) := by
  refine (signedSeries (joint x y) hm spinBound ha.small).unique ?_
  refine (((dot_sum ha.open (vec_cube x) (vec_cube y)).hasSum).mul_left _).congr_fun ?_
  intro i
  rw [← joint_power]
  rfl

def logChange (x y : Spin ms) (a : ℝ) := signedLog (joint x y) spinCoupling a / a^2

lemma log_change (x y : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) :
    logChange x y a = -Moment.dot a (vec x) (vec y) / 2 := by
  have hp := ha.1
  rw [logChange,insert_log x y hm ha]
  field_simp

lemma log_replace (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hb : Tiny b) :
    |logChange x z a - logChange x y b| ≤
      (3*(a^2+b^2) + distAt (vec z) (vec y) 0)/2 := by
  rw [log_change x z hm ha,log_change x y hm hb]
  have hz := rest_bound ha.tail (vec_cube z) (vec_cube x)
  have hy := rest_bound hb.tail (vec_cube y) (vec_cube x)
  have hx := slot_mul (vec_cube z) (vec_cube y) (vec_cube x) 0
  rw [dot_comm _ (vec x),dot_comm _ (vec x)]
  unfold Moment.rest at hz hy
  have hi : slotProd (vec z - vec y) (vec x) 0 =
      slotProd (vec z) (vec x) 0 - slotProd (vec y) (vec x) 0 := by
    simp only [slotProd,Pi.sub_apply,sub_mul]
    exact integral_sub (((vec_cube z).prod (vec_cube x)).int _)
      (((vec_cube y).prod (vec_cube x)).int _)
  rw [hi] at hx
  rw [abs_le] at *
  constructor <;> linarith


end
end OddSpin.Layer
