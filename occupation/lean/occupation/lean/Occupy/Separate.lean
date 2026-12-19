module
public import Occupy.Color

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

variable {I C B : Type} {x : B → I}

def separate (x : B → I) (f : I → C) : I → C ⊕ B :=
  Function.extend x Sum.inr (Sum.inl ∘ f)

theorem sep_hit (hx : Function.Injective x) (f : I → C) (i : B) :
    separate x f (x i) = Sum.inr i := hx.extend_apply _ _ _

theorem sep_miss {i : I} (h : ¬∃ j, x j = i) (f : I → C) :
    separate x f i = Sum.inl (f i) := Function.extend_apply' _ _ _ h

theorem sep_right (hx : Function.Injective x) (f : I → C) (i : I) (b : B) :
    separate x f i = Sum.inr b ↔ x b = i := by
  by_cases h : ∃ j, x j = i
  · obtain ⟨j,rfl⟩ := h
    rw [sep_hit hx,Sum.inr.injEq,hx.eq_iff,eq_comm]
  rw [sep_miss h]
  exact ⟨by simp,fun e => (h ⟨_,e⟩).elim⟩

theorem sep_left (hx : Function.Injective x) (f : I → C) (i : I) (c : C) :
    separate x f i = Sum.inl c ↔ f i = c ∧ ¬∃ j, x j = i := by
  by_cases h : ∃ j, x j = i
  · obtain ⟨j,rfl⟩ := h
    simp [sep_hit hx]
  simp [sep_miss h,h]

variable [Fintype I] [Fintype B] [DecidableEq C] [DecidableEq B]

omit [Fintype B] in
theorem sep_private (hx : Function.Injective x) (f : I → C) (b : B) :
    pop (separate x f) (Sum.inr b) = 1 := by
  classical
  unfold pop
  suffices univ.filter (fun i => separate x f i = Sum.inr b) = {x b} by rw [this,card_singleton]
  ext i
  simp [sep_right hx,eq_comm]

theorem sep_partition (hx : Function.Injective x) (f : I → C) (c : C) :
    pop (separate x f) (Sum.inl c) + pop (f ∘ x) c = pop f c := by
  classical
  let S := univ.filter (fun i => f i = c)
  let p := fun i => ¬∃ j, x j = i
  have he : (S.filter p).card = pop (separate x f) (Sum.inl c) := by
    apply congrArg Finset.card
    ext i
    simp [S,p,sep_left hx]
  have hg : pop (f ∘ x) c = (S.filter fun i => ¬ p i).card := by
    refine card_bij (fun i _ => x i) ?_ (fun _ _ _ _ h => hx h) ?_
    · intro i hi
      have hh := (mem_filter.mp hi).2
      simp only [mem_filter,S,mem_univ,true_and,p,not_not]
      exact ⟨hh,i,rfl⟩
    · intro i hi
      simp only [mem_filter,S,mem_univ,true_and,p,not_not] at hi
      obtain ⟨h,j,rfl⟩ := hi
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [← he,hg,card_filter_add_card_filter_not]
  rfl
end
end Occupy
