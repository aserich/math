module
public import Sockets.Concentration

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {p q : Dist X} {a b C ε : ℝ}

def diff (p q : Dist X) := ∑ x, |p x - q x|

theorem diff_nn (p q : Dist X) : 0 ≤ diff p q := sum_nonneg fun _ _ => abs_nonneg _

theorem diff_ct : Continuous (Function.uncurry (diff (X := X))) :=
  continuous_finsetSum _ fun i _ => (((Dist.continuous_apply i).comp continuous_fst).sub
    ((Dist.continuous_apply i).comp continuous_snd)).abs

theorem diff_eq (h : diff p q = 0) : p = q := by
  apply Selection.Dist.ext
  intro i
  have he := single_le_sum (f := fun x => |p x - q x|) (fun _ _ => abs_nonneg _) (mem_univ i)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (he.trans_eq h))

theorem diff_E (p q : Dist X) {f : X → ℝ} (h : ∀ i, |f i| ≤ C) :
    |p.E f - q.E f| ≤ C * diff p q := by
  rw [Dist.E,Dist.E,← sum_sub_distrib,diff,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem diff_image (p q : Dist X) (v : X → Y) :
    diff (p.image v) (q.image v) ≤ diff p q := by
  classical
  have he (y) : |p.image v y - q.image v y| ≤
      ∑ x, if v x = y then |p x - q x| else 0 := by
    rw [Dist.image_indicator,Dist.image_indicator,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
    split <;> simp
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [sum_comm]
  simp [diff]

theorem image_via (p : Dist X) (e : X ≃ Y) (q : Dist Y) (h : ∀ x, p x = q (e x)) :
    p.image e = q := by
  apply Dist.ext_E
  intro f
  rw [Dist.image_E,Dist.E,Dist.E,← Equiv.sum_comp e (fun x => q x * f x)]
  simp only [h]

theorem joint_change [DecidableEq I] [DecidableEq J] (p : I → Dist X) (e : I ≃ J) :
    (joint p).image (fun z => z ∘ e.symm) = joint (p ∘ e.symm) := by
  refine image_via (joint p) (e.arrowCongr (Equiv.refl X)) _ ?_
  intro z
  rw [joint_apply,joint_apply,← Equiv.prod_comp e]
  simp

theorem joint_sum_equiv [DecidableEq I] [DecidableEq J] (p : I ⊕ J → Dist X) :
    (joint p).image (fun z => (z ∘ Sum.inl,z ∘ Sum.inr)) =
      (joint (p ∘ Sum.inl)).prod (joint (p ∘ Sum.inr)) := by
  refine image_via (joint p) (Equiv.sumArrowEquivProdArrow I J X) _ ?_
  intro z
  rw [joint_apply,Dist.prod_apply,joint_apply,joint_apply,Fintype.prod_sum_type]
  rfl

theorem joint_rows [DecidableEq I] [DecidableEq J] (p : I × J → Dist X) :
    (joint p).image (fun z i j => z (i,j)) =
      joint (fun i => joint (fun j => p (i,j))) := by
  refine image_via (joint p) (Equiv.curry I J X) _ ?_
  intro z
  simp only [joint_apply,Fintype.prod_prod_type]
  rfl

theorem joint_transform_E [DecidableEq I] (p : I → Dist X) (v : I → X → Y)
    (f : (I → Y) → ℝ) :
    (joint p).E (fun z => f (fun i => v i (z i))) =
      (joint fun i => (p i).image (v i)).E f := by
  rw [← joint_transform,Dist.image_E]

theorem joint_bound [DecidableEq I] {p q : I → Dist X} (_ha : 0 ≤ a)
    (h : ∀ i x, p i x ≤ a * q i x) (z : I → X) :
    joint p z ≤ a ^ Fintype.card I * joint q z := by
  refine (Finset.prod_le_prod₀ (s := univ) (fun i _ => (p i).nn (z i))
    (fun i _ => h i (z i))).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,joint_apply]
end
end Sockets

