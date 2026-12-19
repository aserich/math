module
public import OddSpin.Singleton

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Exact two-mark gap and quantitative contact -/

open Moment Set
open Join (left right diff)
variable {ms : List ℝ} {a b c t : ℝ} {w : Box forest}

def single (ha : Tiny a) (y : Mark ms) :=
  vec (posterior (extend (unit (0::ms)) (packet ha y)))

lemma single_slot (ha : Tiny a) (ho : ordered ms) (y : Mark ms) (hw : Bdd w b) (i : ℕ) :
    slotProd (single ha y) w i = a^degree i * slotProd (vec y) w i := by
  rw [raw_slot (show Cube (single ha y) from vec_cube _) hw,raw_slot (vec_cube _) hw,
    pairU,pairU,←integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [good_ae (degree i)] with T h
  simp only [single,vec,coord_raw _ _ _ h.toValid,lone ha ho y i h,mul_assoc]

lemma single_dot (ha : Tiny a) (ho : ordered ms) (y : Mark ms) (hw : Bdd w b) :
    dot a (single ha y) w = a^2*dot (a^2) (vec y) w := by
  rw [dot,dot,←tsum_mul_left]
  apply tsum_congr
  intro i
  rw [single_slot ha ho y hw,degree,pow_mul,pow_succ,Moment.weight,Moment.weight,pow_right_comm a 2,
    pow_right_comm a 2]
  ring

lemma at_mark (ha : Tiny a) (ho : ordered ms) (y z : Mark ms) (n : Join.Counts) :
    diff (profits ha ha y z) n = -(a^2/2) *
      dot a (vec (posterior (bags ha ha y z n))) (vec z-vec y) := by
  rw [dot_comm,dot_sub ha.open (vec_cube _) (vec_cube _) (vec_cube _),dot_comm a (vec z),dot_comm a (vec y)]
  simp only [diff,profits,bags_next,bags_next',revenue_add,insert_log _ _ (levels_of_ordered ho) ha]
  ring

lemma axis_eq (ha : Tiny a) (ho : ordered ms) (y z : Mark ms) :
    diff (profits ha ha y z) left - diff (profits ha ha y z) right =
      a^4/2 * sq (a^2) (vec z-vec y) := by
  have he : vec (posterior (bags ha ha y z left)) = single ha y := by
    rw [show left = 0+left by simp,bags_next]
    simp only [single,bags,lists,bundle_empty]
  have hf : vec (posterior (bags ha ha y z right)) = single ha z := by
    rw [show right = 0+right by simp,bags_next']
    simp only [single,bags,lists,bundle_empty]
  have hu : a^2 ∈ Ioo (0:ℝ) 1 := ⟨pow_pos ha.1 _,pow_lt_one₀ ha.1.le ha.open.2 (by decide)⟩
  have hw := (vec_cube z).sub (vec_cube y)
  rw [at_mark ha ho,at_mark ha ho,he,hf,single_dot ha ho _ hw,single_dot ha ho _ hw,Moment.sq,
    dot_sub hu (vec_cube _) (vec_cube _) hw]
  ring

def tangentGap (c : ℝ) (ha : Tiny a) (y z : Mark ms) :=
  value c ha y - c/2 * dot a (reply c ha y) (vec z-vec y) - value c ha z

lemma contact_cost (ho : ordered ms) (hc : 0≤c) (ha : Tiny a)
    (y z : Mark ms) (ht : t ∈ Icc (0:ℝ) 1) :
    let d := intensity c a
    ((d:ℝ)/2)*t*(a^4/2 * sq (a^2) (vec z-vec y) - 12*((d:ℝ)/2*t)) ≤
      Join.pathCost d t * (2*Real.sqrt (t*tangentGap c ha y z)) := by
  obtain ⟨_,_,h⟩ := (star_lists ho (packet_support ha y) (packet_support ha z)
    (packet_symm _ _) (packet_symm _ _)).realize ho
  have hb := diff_bound ho (packet_support ha y) (packet_support ha z)
  rw [←profits_eq ho] at h hb
  dsimp only
  rw [←axis_eq ha ho]
  have he : tangentGap c ha y z = Join.deficit (profits ha ha y z) (intensity c a)
      (-(c/2 * dot a (reply c ha y) (vec z-vec y))) := by
    rw [tangentGap,←curve_first c ha y z, ←curve_last c ha y z, sub_eq_add_neg _ (c/2*_)]
    rfl
  rw [he]
  apply h.uniform (by simpa using hb) _ _ ht
  intro s hs
  have hh := support ho hc ha y z hs
  rw [←curve_first c ha y z,sub_eq_add_neg,←mul_neg] at hh
  exact hh


end
end OddSpin.Layer
