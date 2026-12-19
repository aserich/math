module
public import OddSpin.SecondPaths

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Identification of the Hessian to first order -/

open Moment OneStep Set
variable {ms : List ℝ} {v : Box forest} {a b : ℝ}

lemma raw02 (w : Box forest) : Tree.raw w 2 = read01 (Moment.pair w) := rfl

lemma leading_eq (x y z : Spin ms) (hm : Allowed ms) (hv : Bdd v b) :
    pairU 2 (Tree.raw v 2) (term x y z 2 0) =
      leadingTerm (vec x) (vec z - vec y) v := by
  let F := contrast x y z 2
  let u := vec z - vec y
  let w := Moment.pair v
  have hu := (vec_cube z).sub (vec_cube y)
  have hw : Test w := ⟨hv.meas 0,b,hv.bd 0⟩
  have hd : pairU 2 (read01 w) (F 2 {0,1}) = slotProd u v 0 := by
    rw [raw_slot hu hv]
    refine integral_congr_ae ?_
    filter_upwards [valid_ae 2] with T h
    rw [show F = contrast x y z 2 from rfl,
      contrast_two x y z hm h le_rfl (by decide) (by decide) (by decide),
      show remain {0,1} = ∅ by decide,test_empty,one_mul,mul_comm]
    rfl
  have h₁ : pairU 3 (read01 w) (F 3 {0,2}) =
      three (Moment.pair (vec x)) (Moment.pair u) w := by
    rw [← flip_three (vec_cube x).pair_meas hu.pair_meas hw.meas]
    refine integral_congr_ae ?_
    filter_upwards [valid_ae 3] with T h
    rw [show F = contrast x y z 2 from rfl,contrast_two x y z hm h (by decide)
      (by decide) (by decide) (by decide),show remain {0,2} = {1,2} by decide,
      two_test x h (by decide) (by decide) (by decide),mul_comm]
    rfl
  have h₂ : pairU 3 (read01 w) (F 3 {1,2}) =
      three (Moment.pair (vec x)) (Moment.pair u) w := by
    refine integral_congr_ae ?_
    filter_upwards [valid_ae 3] with T h
    rw [show F = contrast x y z 2 from rfl,contrast_two x y z hm h (by decide)
      (by decide) (by decide) (by decide),show remain {1,2} = {0,2} by decide,
      two_test x h (by decide) (by decide) (by decide),mul_comm]
    rfl
  have h₄ : pairU 4 (read01 w) (F 4 {2,3}) =
      four (Tree.raw (vec x) 4) (Moment.pair u) w := by
    refine integral_congr_ae ?_
    filter_upwards [valid_ae 4] with T h
    rw [show F = contrast x y z 2 from rfl,contrast_two x y z hm h (by decide)
      (by decide) (by decide) (by decide),show remain {2,3} = Finset.range 4 by decide,
      mul_comm]
    rfl
  change pairU 2 (read01 w) (coef F 2 2 ∅) = leadingTerm (vec x) u v
  rw [pair_two (show Known ms F from contrast_known x y z 2) hw,hd,h₁,h₂,h₄,leadingTerm]
  unfold w; ring

theorem uniform_hessian (x y z : Spin ms) (hm : Levels 0 ms) (ha : Tiny a) (hv : Bdd v b) :
    |jointChange x y z a v - leadingTerm (vec x) (vec z-vec y) v| ≤
      73728 * a * size a (vec z-vec y) * size a v := by
  rw [← leading_eq x y z hm.ok hv]
  exact mixed_estimate x y z hm ha hv


end
end OddSpin.Layer
