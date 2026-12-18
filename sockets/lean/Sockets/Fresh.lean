module
public import Sockets.ShuffleVariance

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y I : Type} [Fintype I] [DecidableEq I] [Fintype X] {u : I → Dist X}
  {a b d c C : ℝ} {i j : I}

theorem supported_le (p : Dist X) {f g : X → ℝ} (h : ∀ i, p i ≠ 0 → f i ≤ g i) :
    p.E f ≤ p.E g := by
  apply sum_le_sum
  intro i _
  by_cases e : p i = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (h i e) (p.nn _)

theorem supported_eq (p : Dist X) {f g : X → ℝ} (h : ∀ i, p i ≠ 0 → f i = g i) :
    p.E f = p.E g :=
  le_antisymm (supported_le p fun i e => (h i e).le)
    (supported_le p fun i e => (h i e).ge)

theorem joint_supported {w : I → X} (h : joint u w ≠ 0) (i : I) : u i (w i) ≠ 0 :=
  fun hi => h (prod_eq_zero (mem_univ i) hi)

theorem joint_set (u : I → Dist X) (i : I) (x : X) :
    (joint u).image (fun z => Function.update z i x) =
    joint (Function.update u i (atom x)) := by
  let v (j : I) (w : X) := if j=i then x else w
  have he (z : I → X) : Function.update z i x = fun j => v j (z j) := by
    funext j
    by_cases h : j=i <;> simp [h,v]
  rw [funext he,joint_transform]
  apply congrArg joint
  funext j
  by_cases h : j=i
  · rw [h,Function.update_self]
    exact Dist.ext_E fun f => by simp [v,Dist.image_E,Dist.atom_E]
  rw [Function.update_of_ne h]
  simpa only [v,h,ite_false] using! (u j).image_id

theorem refresh_joint (u : I → Dist X) (i : I) (f : (I → X) → ℝ) :
    (joint u).E (fun w => (u i).E fun x => f (Function.update w i x)) = (joint u).E f := by
  rw [Dist.swap]
  simp only [← Dist.image_E (joint u) (fun w => Function.update w i _) f,joint_set]
  unfold Dist.E
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have he := (u i).right (fun x => joint (Function.update u i (atom x)) z) (f z)
  rw [joint_mix,Function.update_eq_self] at he
  exact he

theorem joint_one (u : I → Dist X) (i : I) (f : X → ℝ) :
    (joint u).E (fun w => f (w i)) = (u i).E f := by
  rw [← refresh_joint u i]
  simp only [Function.update_self,Dist.const]

theorem joint_two (u : I → Dist X) (h : j ≠ i) (f : X → X → ℝ) :
    (joint u).E (fun w => f (w i) (w j)) = (u j).E fun y => (u i).E fun x => f x y := by
  rw [← refresh_joint u i]
  simp only [Function.update_self,Function.update_of_ne h]
  exact joint_one u j (fun y => (u i).E fun x => f x y)

/-- Average a test over the shuffle after an independent sample. Outside
    of collisions and a small forbidden set one can prescribe all images. -/
theorem on_fresh [DecidableEq Y] (u : I → Dist X) (row : X → Y) (F : I → X → Prop)
    [∀ i x, Decidable (F i x)]
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hC : 0 ≤ C)
    (hrow : ∀ i y, (u i).E (fun x => if row x = y then 1 else 0) ≤ a)
    (hF : ∀ i, (u i).E (fun x => if F i x then 1 else 0) ≤ b)
    {f g : (I → X) → ℝ} (h : ∀ w, joint u w ≠ 0 → Function.Injective (row ∘ w) →
      (∀ i, ¬ F i (w i)) → f w = g w)
    (hfg : ∀ w, joint u w ≠ 0 → |f w - g w| ≤ C) :
    |(joint u).E f - (joint u).E g| ≤ C * (Fintype.card I * (b + Fintype.card I*a)) := by
  let hit (w : I → X) (i : I) : ℝ := if F i (w i) then 1 else 0
  let pair (w : I → X) (i j : I) : ℝ :=
    if j ≠ i then (if row (w i) = row (w j) then 1 else 0) else 0
  let bad (w : I → X) (i : I) := hit w i + ∑ j, pair w i j
  have hn (w i) : 0 ≤ hit w i := by unfold hit;split <;> norm_num
  have hp (w i j) : 0 ≤ pair w i j := by unfold pair;split_ifs <;> norm_num
  have hbad (w i) : 0 ≤ bad w i := add_nonneg (hn w i) (sum_nonneg fun _ _ => hp w i _)
  have he (w) (hw : joint u w ≠ 0) : |f w - g w| ≤ C * ∑ i, bad w i := by
    by_cases hs : 1 ≤ ∑ i, bad w i
    · exact (hfg w hw).trans (le_mul_of_one_le_right hC hs)
    have hl (i) : bad w i < 1 := (single_le_sum (f := bad w)
      (fun i _ => hbad w i) (mem_univ i)).trans_lt (not_le.mp hs)
    have hi : Function.Injective (row ∘ w) := by
      intro i j hij
      by_contra ht
      have hh := single_le_sum (f := pair w i) (fun j _ => hp w i j) (mem_univ j)
      have hd : pair w i j = 1 := by simp [pair,Ne.symm ht,show row (w i) = row (w j) from hij]
      exact (hl i).not_ge (hd.ge.trans (hh.trans (le_add_of_nonneg_left (hn w i))))
    have hq (i) : ¬ F i (w i) := by
      intro ht
      have hh : hit w i = 1 := ite_eq_left ht
      exact (hl i).not_ge (hh.ge.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => hp w i j)))
    rw [h w hw hi hq,sub_self,abs_zero]
    exact mul_nonneg hC (sum_nonneg fun i _ => hbad w i)
  have hq (i j) : (joint u).E (fun w => pair w i j) ≤ a := by
    by_cases hji : j = i
    · simp [pair,hji,ha]
    simp only [pair,hji,ne_eq,not_false_eq_true,ite_true]
    rw [joint_two u hji (fun x y => if row x = row y then 1 else 0)]
    exact ((u j).mono (g := fun _ => a) fun _ => hrow i _).trans_eq ((u j).const _)
  rw [← Dist.sub]
  refine ((joint u).abs_le _).trans ((supported_le _ he).trans ?_)
  rw [Dist.left,(joint u).sum _ bad]
  gcongr
  refine (sum_le_sum (g := fun _ => b + (Fintype.card I:ℝ)*a) ?_).trans_eq (by simp [mul_add])
  intro i _
  unfold bad hit
  rw [Dist.add,joint_one u i (fun x => if F i x then 1 else 0),
    (joint u).sum univ (fun w j => pair w i j)]
  exact add_le_add (hF i) ((sum_le_sum (fun j _ => hq i j)).trans_eq (by simp))
end
end Sockets

