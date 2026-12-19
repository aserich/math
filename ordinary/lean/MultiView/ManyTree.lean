module

public import MultiView.ManyPlans

@[expose] public section

/-! The tree calculation for a tuple of any fixed number of views. -/

namespace MultiView.Many
open Finset
noncomputable section

abbrev Item (V I : Type*) [LinearOrder V] := Edge V × I × I
abbrev Tables (V I : Type*) [LinearOrder V] := Item V I → ℝ

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def entry (e : Tuple V I) (p : Edge V) : Item V I := (p, e p.val.1, e p.val.2)

def ends (p : Item V I) : Finset I := {p.2.1,p.2.2}

def others (a : V) (e : Tuple V I) := (univ.image e).erase (e a)

def arena (a : V) (I : Type*) [DecidableEq I] : Arena I (Tuple V I) (Item V I) where
  anchor := fun e => e a
  others := others a
  items := fun e => univ.image (entry e)
  ends := ends
  fan := Fintype.card V
  width := fun e => (card_le_card (erase_subset _ _)).trans (card_image_le.trans (card_univ.le))
  inhabitedEnds := fun p => ⟨p.2.1, by simp [ends]⟩
  covers := by
    intro e u hu
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    rw [others, insert_erase (mem_image_of_mem _ (mem_univ _))]
    simp only [ends, entry, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩

variable (a : V) (W : Tables V I) (c : I → ℝ)

def falseWeight (p : Item V I) : ℝ := if p.2.1 = p.2.2 then 0 else W p

def known (i : I) (p : Edge V) := W (p,i,i)

def weight (e : Tuple V I) := ∑ p, W (entry e p)

def H (t : ℕ) := (arena a I).value (falseWeight W) c t

omit [Fintype I] in
theorem entries (e : Tuple V I) (f : Item V I → ℝ) :
    ∑ p ∈ (arena a I).items e, f p = ∑ p, f (entry e p) := by
  exact sum_image (f := f) (fun _ _ _ _ h => congrArg Prod.fst h)

omit [Fintype I] [DecidableEq I] in
theorem weight_diag (i : I) :
    weight W (diag i) = ∑ p, known W i p := rfl

theorem H_diag (t : ℕ) (i : I) : H a W c t (diag i) = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [H, Arena.value, entries]
    have ho : (arena a I).others (diag i) = ∅ := by
      ext j
      simp [arena, others, diag]
      grind
    simp [ho, falseWeight, entry, diag]

/-- All entries of a tuple split into cross-object entries and entries
lying inside singleton-object groups of views. -/
theorem decomposition (e : Tuple V I) :
    weight W e = (∑ p ∈ (arena a I).items e, falseWeight W p) +
      ∑ i, inside (known W i) (group e i) := by
  rw [entries]
  unfold weight inside
  rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single_of_mem (e p.val.1) (mem_univ _)]
  · by_cases h : e p.val.1 = e p.val.2
    · simp [falseWeight, entry, known, h]
    · simp [falseWeight, entry, h, Ne.symm h]
  · intro j _ hj
    simp [Ne.symm hj]

omit [Fintype I] in
theorem compatible {e f : Tuple V I} {i : I} (ha : f a = i)
    (hd : Disjoint (group e i) (group f i)) : (arena a I).compatible e i f := by
  refine ⟨ha, ?_⟩
  intro u hu hi hf
  obtain ⟨p,_,rfl⟩ := mem_image.mp hu
  obtain ⟨q,_,he⟩ := mem_image.mp hf
  have hp : q = p := congrArg Prod.fst he
  subst q
  have h1 : f p.val.1 = e p.val.1 := congrArg (fun x : Item V I => x.2.1) he
  have h2 : f p.val.2 = e p.val.2 := congrArg (fun x : Item V I => x.2.2) he
  change i ∈ ({e p.val.1, e p.val.2} : Finset I) at hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with h|h
  · exact disjoint_left.mp hd (show p.val.1 ∈ group e i by simp [h]) (by simp [h1,h])
  · exact disjoint_left.mp hd (show p.val.2 ∈ group e i by simp [h]) (by simp [h2,h])

end
end MultiView.Many
