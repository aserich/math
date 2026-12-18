module
public import Erasure.Increment

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {F G : (I → Bool) → ℝ}
    {a b c ε : ℝ} {D : I → Bias}

def switchAt (j : I) : Equiv.Perm ((I → Bool) × Bool) :=
  Function.Involutive.toPerm
    (fun z => (Function.update z.1 j z.2,z.1 j))
    (by intro z; simp)

theorem exchange (D : I → Bias) (j : I) (y : Bias) (F : (I → Bool) → ℝ) :
    (joint (Function.update D j y)).E F =
      (joint D).E fun s => y.E fun c => F (Function.update s j c) := by
  let L := fun z : (I → Bool) × Bool => joint D z.1 * (y z.2 * F (Function.update z.1 j z.2))
  have hh (s : I → Bool) (x : Bool) : joint D (Function.update s j x) =
      D j x * ∏ i ∈ univ.erase j, D i (s i) := by
    rw [joint_apply,← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    exact congrArg (D j x * ·) (prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (mem_erase.mp hi).1])
  have ht : (joint D).E (fun s => y.E fun c => F (Function.update s j c)) = ∑ z, L z := by
    simp only [L,Selection.Dist.E,Fintype.sum_prod_type,mul_sum]
  rw [ht,← Equiv.sum_comp (switchAt j) L,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  have he (c : Bool) : L (switchAt j (s,c)) =
      D j c * (joint (Function.update D j y) s * F s) := by
    change joint D (Function.update s j c) * (y (s j) *
      F (Function.update (Function.update s j c) j (s j))) = _
    rw [hh,Function.update_idem,Function.update_eq_self,joint_update]
    ring
  simp_rw [he]
  rw [← sum_mul,Selection.Dist.one,one_mul]

def step (F : (I → Bool) → ℝ) (j : I) (s : I → Bool) :=
  F (Function.update s j true) - F (Function.update s j false)

theorem change (ha : a ∈ Probability) (hb : b ∈ Probability)
    (F : (I → Bool) → ℝ) (D : I → Bias) (j : I) :
    (joint (Function.update D j (coin hb))).E F -
    (joint (Function.update D j (coin ha))).E F =
    (b-a) * (joint D).E (step F j) := by
  rw [exchange,exchange,← Selection.Dist.sub,← Selection.Dist.left]
  apply Selection.Dist.eq
  intro s
  simp only [Selection.Dist.E,Fintype.sum_bool,coin1,coin0,step]
  ring

omit [Fintype I] in
theorem step_nn (h : Monotone F) (i : I) (s : I → Bool) : 0 ≤ step F i s := by
  apply sub_nonneg.mpr (h _)
  intro j
  by_cases he : j = i
  · simp [he]
  simp [he]


def coins (ha : a ∈ Probability) (hb : b ∈ Probability) (S : Finset I) (i : I) :=
  if i ∈ S then coin hb else coin ha

theorem addition (ha : a ∈ Probability) (hb : b ∈ Probability)
    (F : (I → Bool) → ℝ) (S : Finset I) {j : I} (hj : j ∉ S) :
    (joint (coins ha hb (insert j S))).E F =
    (joint (coins ha hb S)).E F + (b-a) * (joint (coins ha hb S)).E (step F j) := by
  have hh : Function.update (coins ha hb S) j (coin hb) =
      coins ha hb (insert j S) := by
    funext i
    by_cases h : i = j <;> simp [h,coins]
  have hl : Function.update (coins ha hb S) j (coin ha) = coins ha hb S := by
    exact (congrArg (Function.update (coins ha hb S) j) (show coin ha =
      coins ha hb S j by simp [coins,hj])).trans (Function.update_eq_self _ _)
  have := change ha hb F (coins ha hb S) j
  rw [hh,hl] at this
  linarith

theorem coin_between (ha : a ∈ Probability) (hb : b ∈ Probability)
    (hu : a ≤ b) (h : Monotone F) (S : Finset I) :
    (joint fun _ => coin ha).E F ≤ (joint (coins ha hb S)).E F ∧
    (joint (coins ha hb S)).E F ≤ (joint fun _ => coin hb).E F := by
  have hl (S T : Finset I) (hST : S ⊆ T) :
      (joint (coins ha hb S)).E F ≤ (joint (coins ha hb T)).E F := by
    suffices ∀ U : Finset I,
        (joint (coins ha hb S)).E F ≤ (joint (coins ha hb (U ∪ S))).E F from
      by simpa [union_eq_left.mpr hST] using this T
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j U hj ih =>
      rw [insert_union]
      by_cases h' : j ∈ U ∪ S
      · rwa [insert_eq_of_mem h']
      rw [addition _ _ _ _ h']
      exact ih.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu)
        (((joint _).const 0).symm.trans_le ((joint _).mono (step_nn h j)))))
  have he := hl _ _ (empty_subset S)
  have hm := hl _ _ (subset_univ S)
  simpa only [show coins ha hb (∅ : Finset I) = fun _ => coin ha by ext; simp [coins],
    show coins ha hb (univ : Finset I) = fun _ => coin hb by ext; simp [coins]]
    using And.intro he hm

end
end OnePool.Erasure
