module
public import Occupy.Force

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {I J C : Type} {T U : Finset (I × J)} {e : I ≃ J} {f : I → C} {g : J → C}
variable [DecidableEq I] [DecidableEq J] [DecidableEq C]

omit [DecidableEq I] [DecidableEq J] in
theorem useCount_pop (T : Finset (I × J)) (f : I → C) (c : C) :
    useCount T f c = pop (f ∘ fun p : ↥T => p.val.1) c := by
  rw [pop_sum,useCount,card_filter]
  exact sum_subtype T (fun _ => Iff.rfl) _

omit [DecidableEq I] [DecidableEq J] in
theorem useCount_le (T : Finset (I × J)) (f : I → C) (c : C) :
    useCount T f c ≤ T.card := card_filter_le _ _

omit [DecidableEq I] [DecidableEq J] in
theorem useCount_sum [Fintype C] (T : Finset (I × J)) (f : I → C) :
    ∑ c, useCount T f c = T.card := by
  unfold useCount
  exact (card_eq_sum_card_fiberwise (fun i _ => mem_univ (f i.1))).symm

theorem useCount_union (h : Disjoint T U) (f : I → C) (c : C) :
    useCount (T ∪ U) f c = useCount T f c + useCount U f c := by
  unfold useCount
  rw [filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h)]

variable [Fintype I] [Fintype J]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem Valid.le (h : Valid T f g) (c : C) : useCount T f c ≤ pop f c := by
  classical
  rw [useCount_pop,← sep_partition h.left_inj f c]
  exact Nat.le_add_left _ _

theorem Valid.extend_card [Fintype C] (h : Valid T f g) (h0 : ∀ c, pop f c = pop g c) :
    (extW f g T).card = ∏ c, (pop f c - useCount T f c).factorial := by
  let x := fun p : ↥T => p.val.1
  let y := fun p : ↥T => p.val.2
  have he : g ∘ y = f ∘ x := funext fun p => h.colors _ p.property
  have hx (c : C) : pop (separate x f) (Sum.inl c) = pop f c - useCount T f c := by
    rw [useCount_pop,← sep_partition h.left_inj f c,Nat.add_sub_cancel]
  have hg (c : C ⊕ ↥T) : pop (separate x f) c = pop (separate y g) c := by
    cases c with
    | inr i => rw [sep_private h.left_inj,sep_private h.right_inj]
    | inl c =>
      have hh := sep_partition (x:=y) h.right_inj g c
      rw [he,← h0] at hh
      exact Nat.add_right_cancel ((sep_partition h.left_inj f c).trans hh.symm)
  rw [extW_sep h,box_card hg,Fintype.prod_sum_type]
  simp only [hx,sep_private (x:=x) h.left_inj,Nat.factorial_one,prod_const_one,mul_one]

theorem Valid.nonempty [Fintype C] (h : Valid T f g) (h0 : ∀ c, pop f c = pop g c) :
    (extW f g T).Nonempty :=
  card_pos.mp ((h.extend_card h0).symm ▸ (prod_pos fun _ _ => Nat.factorial_pos _))

theorem Valid.falling [Fintype C] (h : Valid T f g) (h0 : ∀ c, pop f c = pop g c) :
    (extW f g T).card * ∏ c, (pop f c).descFactorial (useCount T f c) = (box f g).card := by
  rw [h.extend_card h0,box_card h0,← prod_mul_distrib]
  exact prod_congr rfl fun c _ => Nat.factorial_mul_descFactorial (h.le c)

theorem extW_union (f : I → C) (g : J → C) (T U : Finset (I × J)) :
    extW f g (T ∪ U) = (extW f g T).filter (fun e => ∀ p ∈ U, e p.1 = p.2) := by
  ext e
  rw [mem_filter,in_extW,in_extW]
  simp only [assigned,forall_mem_union,and_assoc]
end
end Occupy
