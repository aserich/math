module
public import UE.Code
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {R S C : Type}

abbrev Match (d : R → C) (c : S → C) := {f : R ≃ S // ∀ r, c (f r) = d r}
abbrev Fiber (d : R → C) (a : C) := {r // d r = a}

def restrictMatch {d : R → C} {c : S → C} (f : Match d c) (a : C) :
    Fiber d a ≃ Fiber c a where
  toFun r := ⟨f.val r.val, (f.property r.val).trans r.property⟩
  invFun s := ⟨f.val.symm s.val, by
    rw [← f.property, Equiv.apply_symm_apply]
    exact s.property⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

def merge {d : R → C} {c : S → C} (f : ∀ a, Fiber d a ≃ Fiber c a) (r : R) :=
   (f (d r) ⟨r, rfl⟩).val

theorem merge_at {d : R → C} {c : S → C} (f : ∀ a, Fiber d a ≃ Fiber c a)
    {a : C} (r : Fiber d a) : merge f r.val = (f a r).val := by
  obtain ⟨r,rfl⟩ := r
  rfl

def combine {d : R → C} {c : S → C} (f : ∀ a, Fiber d a ≃ Fiber c a) : Match d c :=
  ⟨{ toFun := merge f
     invFun := merge (fun a => (f a).symm)
     left_inv := fun r => by
       unfold merge
       have h := merge_at (fun a => (f a).symm) (f (d r) ⟨r,rfl⟩)
       rw [Equiv.symm_apply_apply] at h
       exact h
     right_inv := fun s => by
       have h := merge_at f ((f (c s)).symm ⟨s,rfl⟩)
       rw [Equiv.apply_symm_apply] at h
       exact h },
   fun r => (f (d r) ⟨r,rfl⟩).property⟩

def splitClasses (d : R → C) (c : S → C) :
    Match d c ≃ (∀ a, Fiber d a ≃ Fiber c a) where
  toFun := restrictMatch
  invFun := combine
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv f := funext fun _ => Equiv.ext fun r => Subtype.ext (merge_at f r)

variable [Fintype R] [Fintype S] [Fintype C]
  [DecidableEq R] [DecidableEq S] [DecidableEq C]

theorem matchingCount (d : R → C) (c : S → C)
    (h : ∀ a, Fintype.card (Fiber d a) = Fintype.card (Fiber c a)) :
    Fintype.card (Match d c) = ∏ a, (Fintype.card (Fiber d a)).factorial := by
  rw [Fintype.card_congr (splitClasses d c), Fintype.card_pi]
  exact Finset.prod_congr rfl fun a _ => Fintype.card_equiv (Fintype.equivOfCardEq (h a))

end
end UE

