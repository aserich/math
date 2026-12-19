module
public import OddSpin.CommonGrid

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Uniform continuity before completion -/

open Moment Set
variable {a b c : ℝ} {x y z w : Box forest} {ms ns : List ℝ}

def gap (x y : Box forest) := distAt x y 0 + high x y
lemma gap_nn (x y : Box forest) : 0 ≤ gap x y := add_nonneg (dist_ge ..) (high_ge ..)
lemma at_symm (x y : Box forest) (i : ℕ) : distAt x y i = distAt y x i :=
  integral_congr_ae (Eventually.of_forall fun _ => abs_sub_comm ..)
lemma gap_comm (x y : Box forest) : gap x y = gap y x := by
  simp only [gap,high,at_symm x y]

lemma size_congr (h : Same x y) (a : ℝ) : size a x = size a y := by
  rw [size,size,Moment.sq,Moment.sq,h.dot_eq,dot_comm a y x,h.dot_eq]

lemma sub_congr (h : Same x y) (g : Same z w) : Same (x-z) (y-w) :=
  fun i => (h i).sub (g i)

lemma gap_congr (h : Same x y) (g : Same z w) : gap x z = gap y w := by
  have he (i : ℕ) : distAt x z i = distAt y w i :=
    integral_congr_ae (((h i).sub (g i)).mono fun _ he => congrArg abs he)
  simp only [gap,high,he]

lemma dot_near (ha : Tiny a) (hx : Cube x) (hy : Cube y) (hw : Bdd w b) :
    |dot a (x-y) w| ≤ gap x y * b := by
  have hb : 0≤b := (abs_nonneg _).trans (hw.pair_bd 0)
  have he := (rest_diff ha.tail hx hy hw)
  change |dot a (x-y) w - slotProd (x-y) w 0| ≤ _ at he
  have hl := (abs_sub_le (dot a (x-y) w) (slotProd (x-y) w 0) 0)
  simp only [sub_zero] at hl
  have ht : a^2 ≤ 1 := pow_le_one₀ ha.1.le ha.open.2.le
  have hp := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (high_ge x y) ht) hb
  exact hl.trans ((add_le_add (he.trans hp) (slot_mul hx hy hw 0)).trans_eq
    (by unfold gap; ring))

lemma size_gap (ha : Tiny a) (hx : Cube x) (hy : Cube y) :
    size a (x-y)^2 ≤ 2*gap x y := by
  rw [size_sq]
  exact ((le_abs_self _).trans (dot_near ha hx hy (hx.sub hy))).trans_eq (by ring)

lemma response_lip (ho : ordered ms) (hc : 0 ≤ c) (ha : Tiny a) (y z : Mark ms) :
    size a (reply c ha z - reply c ha y) ≤
      c * 1024 * size a (vec z - vec y) := by
  let u := reply c ha z - reply c ha y
  have hw : Bdd u (1+1) := (reply_cube ..).sub (reply_cube ..)
  have hu := size_nn a u
  rcases hu.eq_or_lt with hh|hh
  · rw [← show 0 = size a (reply c ha z - reply c ha y) from hh]
    exact mul_nonneg (by positivity) (size_nn ..)
  apply le_of_mul_le_mul_right _ hh
  change size a u * size a u ≤ _
  rw [←pow_two,size_sq]
  obtain ⟨t,_,he⟩ := response_mvt hc ha y z hw
  change dot a u u = _ at he
  rw [Moment.sq,he]
  refine (le_abs_self _).trans (Replica.avg_bdd fun n => ?_)
  rw [abs_mul,abs_of_nonneg hc]
  let P := posterior (bags ha ha y z n)
  have hp := ha.1
  have hr := geometric_bd (slot_sum P y z (levels_of_ordered ho) ha hw).hasSum
    (mul_nonneg (by norm_num) (mul_nonneg (size_nn ..) (size_nn ..)))
    (by positivity : 0 ≤ 8*a) (by linarith [ha.2]) (slot_bd P y z (levels_of_ordered ho) ha hw)
  exact (mul_le_mul_of_nonneg_left hr hc).trans_eq (by ring)

lemma all_response_lip (ho : ordered ms) (hg : ordered ns)
    (hc : 0 ≤ c) (ha : Tiny a) (y : Mark ms) (z : Mark ns) :
    size a (reply c ha z - reply c ha y) ≤
      c * 1024 * size a (vec z - vec y) := by
  obtain ⟨_,hl,_,⟨e⟩,⟨f⟩⟩ := merge_grids ho hg
  have h := response_lip hl hc ha (e.refine y) (f.refine z)
  rwa [size_congr (sub_congr (f.same_reply hl _ _ _) (e.same_reply hl _ _ _)),
    size_congr (sub_congr (f.same hl _) (e.same hl _))] at h

lemma all_support (ho : ordered ms) (hg : ordered ns)
    (hc : 0 ≤ c) (ha : Tiny a) (y : Mark ms) (z : Mark ns) :
    value c ha z ≤ value c ha y - c/2 * dot a (reply c ha y) (vec z - vec y) := by
  obtain ⟨_,hl,_,⟨e⟩,⟨f⟩⟩ := merge_grids ho hg
  have h := support_end hl hc ha (e.refine y) (f.refine z)
  rw [f.same_value,e.same_value,(e.same_reply hl c ha y).dot_eq,dot_comm,
    (sub_congr (f.same hl _) (e.same hl _)).dot_eq,dot_comm] at h
  exact h

lemma all_value_lip (ho : ordered ms) (hg : ordered ns)
    (hc : 0 ≤ c) (ha : Tiny a) (y : Mark ms) (z : Mark ns) :
    |value c ha z - value c ha y| ≤ c/2 * gap (vec z) (vec y) := by
  have h := all_support ho hg hc ha y z
  have g := all_support hg ho hc ha z y
  rw [dot_comm] at h g
  have hu := dot_near ha (vec_cube z) (vec_cube y) (reply_cube c ha y)
  have hv := dot_near ha (vec_cube y) (vec_cube z) (reply_cube c ha z)
  rw [gap_comm] at hv
  have k := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hc
  have l := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩


end
end OddSpin.Layer
