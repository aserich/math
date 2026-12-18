module
public import Cycles.Marginal

@[expose] public section
namespace Cycles.Marginal
noncomputable section
open Finset MeasureTheory Labels
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X]
  [OrderTop X] {S T : Finset I} {i j : I} {A B : (I → X) → Prop}

def pin (j : I) (a : X) (x : I → X) := x j = a

omit [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X] [OrderTop X] in
theorem full : Full (fun _ : I → X => True) S :=
  fun x => ⟨x,trivial,fun _ _ => rfl⟩

omit [Fintype I] [Fintype X] [LinearOrder X] [OrderBot X] [OrderTop X] in
theorem pin_full (hj : j ∉ S) (a : X) : Full (pin j a) S :=
  fun x => ⟨Function.update x j a,Function.update_self .., fun a hi =>
    Function.update_of_ne (fun e : a = j => hj (e ▸ hi)) _ _⟩

variable {p : Dist (I → X)} (hp : ∀ x, 0 < p x) (hl : p.LSM) (r : Priority I)

include hp hl
omit [OrderTop X] in
theorem draw_le (hs : Full A S) (ht : Full B T) {x y : I → X}
    (h : ∀ z w, slice A (before r S i) x z → slice B (before r T i) y w →
      slice A (before r S i) x (z ⊓ w) ∧ slice B (before r T i) y (z ⊔ w)) (u : ℝ) :
    (kernel p r S A i x).draw u ≤ (kernel p r T B i y).draw u := by
  have ha : 0 < p.event (slice A (before r S i) x) := p.event_pos hp (hs.sub (filter_subset _ _) x)
  have hb : 0 < p.event (slice B (before r T i) y) := p.event_pos hp (ht.sub (filter_subset _ _) y)
  generalize hz : (kernel p r S A i x).draw u = a
  have hc : (kernel p r S A i x).tail a ≤ (kernel p r T B i y).tail a := by
    unfold kernel Dist.tail
    rw [Dist.image_E,Dist.image_E]
    refine p.ordered hl ha hb h _ (fun v => ?_) ?_
    · split <;> simp
    intro v v' hv
    by_cases e : a ≤ v i
    · simp [e,e.trans (hv i)]
    simp only [ite_eq_right e]
    split <;> simp
  have he := (Dist.draw_event (kernel p r S A i x) u a).mp hz.ge
  exact (Dist.draw_event ..).mpr (he.imp_right (fun h' => h'.trans hc))

def bare (p : Dist (I → X)) (r : Priority I) (S : Finset I) :=
  sample p r S (fun _ => True)

theorem sandwich (hj : j ∉ S) (hst : S ⊆ T) (hts : T ⊆ insert j S)
    (u : I → ℝ) (hi : i ∈ S) :
    sample p r S (pin j ⊥) u i ≤ bare p r T u i ∧
      bare p r T u i ≤ sample p r S (pin j ⊤) u i := by
  let x := sample p r S (pin j ⊥) u
  let y := bare p r T u
  let z := sample p r S (pin j ⊤) u
  induction i using (measure (fun i => (r i).val)).wf.induction with
  | h i ih =>
    have hm (a : I) (h : a ∈ before r S i) : a ∈ before r T i :=
      mem_before.mpr ⟨hst (mem_before.mp h).1,(mem_before.mp h).2⟩
    have hn (a : I) (h : a ∈ before r T i) (e : a ≠ j) : a ∈ before r S i :=
      mem_before.mpr ⟨(mem_insert.mp (hts (mem_before.mp h).1)).resolve_left e,(mem_before.mp h).2⟩
    have hk (a : I) (h : a ∈ before r S i) : x a ≤ y a ∧ y a ≤ z a :=
      ih a (mem_before.mp h).2 (mem_before.mp h).1
    unfold bare
    rw [sample_eq p r S (pin j ⊥),sample_eq p r S (pin j ⊤),sample_eq p r T]
    constructor
    · refine draw_le hp hl r (pin_full hj _) full ?_ (u i)
      rintro v w ⟨hv,hv'⟩ ⟨_,hw'⟩
      change v j = ⊥ at hv
      refine ⟨⟨show v j ⊓ w j = ⊥ by rw [hv,bot_inf_eq],?_⟩,trivial,?_⟩
      · intro a ha
        exact (inf_eq_left.mpr ((hv' _ ha).trans_le
          ((hk _ ha).1.trans_eq (hw' _ (hm _ ha)).symm))).trans (hv' _ ha)
      intro a ha
      apply Eq.trans _ (hw' a ha)
      refine sup_eq_right.mpr ?_
      by_cases he : a = j
      · rw [he,hv]; exact bot_le
      exact (hv' _ (hn _ ha he)).trans_le ((hk _ (hn _ ha he)).1.trans_eq (hw' _ ha).symm)
    · refine draw_le hp hl r full (pin_full hj _) ?_ (u i)
      rintro v w ⟨_,hv'⟩ ⟨hw,hw'⟩
      change w j = ⊤ at hw
      refine ⟨⟨trivial,?_⟩,show v j ⊔ w j = ⊤ by rw [hw,sup_top_eq],?_⟩
      · intro a ha
        apply Eq.trans _ (hv' a ha)
        refine inf_eq_left.mpr ?_
        by_cases he : a = j
        · rw [he,hw]; exact le_top
        exact (hv' _ ha).trans_le ((hk _ (hn _ ha he)).2.trans_eq (hw' _ (hn _ ha he)).symm)
      intro a ha
      exact (sup_eq_right.mpr ((hv' _ (hm _ ha)).trans_le
        ((hk _ ha).2.trans_eq (hw' _ ha).symm))).trans (hw' _ ha)

end
end Cycles.Marginal
