module
public import Bethe.OrderRecord

@[expose] public section
namespace Bethe.OrderBall.Record
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W τ : ℝ} {x y : Input} {u v : Mark} {A B : Branch} {r : ℕ}


theorem mono (W : ℝ) : Monotone (box W) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem shown (W : ℝ) (h : Seen τ u v) : showMark W τ u = showMark W τ v := by
  refine Prod.ext (congrArg (box W) h.1) (Prod.ext (congrArg (box 1) h.2.1) ?_)
  simp only [showMark,← h.2.1]
  split
  next hx => rw [h.2.2 ((mono 1).reflect_lt hx)]
  rfl

theorem keep_match (W : ℝ) (h : Match τ r A B) :
    Match (box 1 τ) r (keep W τ r A) (keep W τ r B) := by
  induction r generalizing A B with
  | zero => exact congrArg (box W) h
  | succ r ih =>
    obtain ⟨hb,e,he⟩ := h
    rw [keep,keep]
    refine ⟨congrArg (box W) hb,e,fun i => ?_⟩
    erw [mark _ _ _ i.property,mark _ _ _ (e i).property,
      descend _ _ _ i.property,descend _ _ _ (e i).property]
    refine ⟨?_,ih (he i).2⟩
    have hu := shown W (he i).1
    simp only [Function.comp_apply,hu,Seen,eq_self,implies_true,and_self]

theorem observe_same (W : ℝ) (h : Same r x y) :
    Same r (observe W r x) (observe W r y) := by
  unfold observe
  rw [← h.1.2.1]
  have hh : Seen (box 1 x.1.2.1) (showMark W x.1.2.1 x.1) (showMark W x.1.2.1 y.1) := by
    rw [shown W h.1];exact ⟨rfl,rfl,fun _ => rfl⟩
  refine ⟨hh,?_⟩
  rcases h.2 with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨keep_match W a,keep_match W b⟩
  exact Or.inr ⟨keep_match W a,keep_match W b⟩

theorem box_eq {x : ℝ} (h : x ∈ Set.Icc 0 W) : box W x = x := by
  rw [box,min_eq_right h.2,max_eq_right h.1]

def ValidMark (W : ℝ) (u : Mark) :=
  u.1 ∈ Set.Icc 0 W ∧ UnitProb u.2.1 ∧ UnitProb u.2.2

def Valid (W : ℝ) (A : Branch) :=
  ∀ l, (A l).1 ∈ Set.Icc 0 W ∧ ∀ i, ValidMark W ((A l).2.2 i)

theorem seen_shown (ht : UnitProb τ) (h : ValidMark W u) :
    Seen τ u (showMark W τ u) := by
  simp only [Seen,showMark,box_eq h.1,box_eq h.2.1,box_eq h.2.2,box_eq ht]
  exact ⟨trivial,trivial,fun he => (ite_eq_left he).symm⟩

theorem kept (ht : UnitProb τ) (h : Valid W A) :
    Match τ r A (keep W τ r A) := by
  induction r generalizing A with
  | zero => exact (box_eq (h []).1).symm
  | succ r ih =>
    rw [keep]
    refine ⟨(box_eq (h []).1).symm,Equiv.refl _,fun i => ?_⟩
    erw [mark _ _ _ i.property,descend _ _ _ i.property]
    exact ⟨seen_shown ht ((h []).2 _),ih (fun l => h (i.val::l))⟩

theorem observed (h : ValidMark W x.1) (ha : Valid W x.2.1) (hb : Valid W x.2.2) (r : ℕ) :
    Same r x (observe W r x) :=
  ⟨seen_shown h.2.1 h,Or.inl ⟨kept h.2.1 ha,kept h.2.1 hb⟩⟩

end
end Bethe.OrderBall.Record
