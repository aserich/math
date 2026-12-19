module
public import OddSpin.CompareStars

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The complete two-insertion expansion, including the higher moments -/
open Moment Set
variable {ms : List ℝ} {a b c : ℝ} {w : Box forest}

lemma dot_bound {x : Box forest} (hx : Cube x) (hw : Bdd w b) (ha : Tiny a) :
    |dot a x w| ≤ (∑' i, Moment.weight a i)*b := by
  rw [←tsum_mul_right]
  apply (abs_le.mpr ⟨?_,?_⟩)
  · rw [←tsum_neg]
    refine Summable.tsum_le_tsum (fun i => ?_) (((summable_weight ha.open).mul_right b).neg)
      (dot_sum ha.open hx hw)
    have h : |slotProd x w i| ≤ 1*b :=
      Replica.avg_bdd (ν:=(axis forest i).law) ((hx.prod hw).bd i)
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp h).1 (weight_nonneg a i)
  · refine Summable.tsum_le_tsum (fun i => ?_) (dot_sum ha.open hx hw)
      ((summable_weight ha.open).mul_right _)
    have h : |slotProd x w i| ≤ 1*b :=
      Replica.avg_bdd (ν:=(axis forest i).law) ((hx.prod hw).bd i)
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp h).2 (weight_nonneg a i)

lemma as_scaled (x : Roots ms) (y z : Mark ms) (ha : Tiny a) (hw : Bdd w b) (i : ℕ) :
    slotChange (posterior x) y z a w i = Moment.weight a i *
      slotProd (vec (posterior (extend x (packet ha z))) -
        vec (posterior (extend x (packet ha y)))) w i / a^2 := by
  let dz := vec (posterior (extend x (packet ha z)))
  let dy := vec (posterior (extend x (packet ha y)))
  change _ = Moment.weight a i*slotProd (dz-dy) w i / a^2
  have hq : slotProd (dz-dy) w i = slotProd w (dz-dy) i := by simp [slotProd,mul_comm]
  have hd : Bdd (dz-dy) (1+1) := (vec_cube _).sub (vec_cube _)
  rw [hq,raw_slot hw hd,slotChange,mul_div_assoc,pairU,pairU,←integral_div]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [valid_ae (degree i)] with T h
  have hk : 0 < degree i := by unfold degree; omega
  simp only [raw_sub,dz,dy,vec,coord_raw _ _ _ h,posterior_add ha x z hk h,posterior_add ha x y hk h,
    scaled,slopeMark]
  ring

lemma diffs_eq (x : Roots ms) (y z : Mark ms) (ha : Tiny a) (hw : Bdd w b) :
    diffMark (fun u => dot a u w) x ha z - diffMark (fun u => dot a u w) x ha y =
    jointChange (posterior x) y z a w := by
  simp only [jointChange,as_scaled _ _ _ ha hw,tsum_div_const]
  change _ = dot a (vec (posterior (extend x (packet ha z))) - vec (posterior (extend x (packet ha y)))) w/a^2
  rw [dot_sub ha.open (vec_cube _) (vec_cube _) hw]
  unfold diffMark; ring

lemma response_mvt (hc : 0≤c) (ha : Tiny a) (y z : Mark ms) (hw : Bdd w b) :
    ∃ t ∈ Ioo (0:ℝ) 1, dot a (reply c ha z - reply c ha y) w =
      ∫ n, c*jointChange (posterior (bags ha ha y z n)) y z a w
        ∂Join.law (Join.rates (intensity c a) t) := by
  obtain ⟨t,ht,h⟩ := compare_response hc ha ha y z (F:=fun u => dot a u w)
    (fun _ hu => dot_bound hu hw ha)
    (fun _ _ hh => expected_dot _ hh hw ha.open)
  rw [dot_sub ha.open (reply_cube ..) (reply_cube ..) hw,h]
  exact ⟨t,ht,integral_congr_ae (Eventually.of_forall fun _ => congrArg _ (diffs_eq _ _ _ ha hw))⟩


end
end OddSpin.Layer
