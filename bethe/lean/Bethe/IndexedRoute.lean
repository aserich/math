module
public import Bethe.IndexedBonds

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}

variable {u : Tape} {w : Labels.Ω} {hc : 0 < c} {L : Law c W}


theorem prepare (h : Reduced a.near i d (l++[j])) :
    Reduced a.near i d l ∧ j ∈ a.near (l.getLastD i) := by
  induction l generalizing i d with
  | nil => exact ⟨trivial,h.1⟩
  | cons k l ih =>
    rw [List.cons_append,Reduced] at h
    obtain ⟨ht,hj⟩ := ih h.2.2
    rw [List.getLastD_cons]
    exact ⟨⟨h.1,h.2.1,ht⟩,hj⟩

theorem drop (h : Reduced a.near i d l) : Reduced a.near i d l.dropLast := by
  induction l using List.reverseRecOn with
  | nil => exact trivial
  | append_singleton m j _ => simp [(prepare h).1]

theorem last_step (a : Net c W) (z : Hue) (i j : ℕ) (l : List ℕ) :
    a.encode z i (l++[j]) = a.encode z i l ++ [a.rank z (l.getLastD i) j] := by
  induction l generalizing i with
  | nil => rfl
  | cons k l ih =>
    rw [List.cons_append,encode,ih,encode,List.cons_append,List.getLastD_cons]

abbrev Path (a : Net c W) (i : ℕ) := {l : List ℕ // Reduced a.near i none l ∧ l ≠ []}

def whereAt (l : Path a i) := key (l.val.dropLast.getLastD i) (l.val.getLastD i)

theorem whereAt_inj (a : Net c W) (i : ℕ) :
    Function.Injective (fun l : Path a i => whereAt l) := by
  intro l m h
  rcases key_equal.mp h with he|he
  · exact Subtype.ext (a.forest _ _ _ l.property.1 m.property.1 he.2)
  have hl := a.forest _ _ _ (drop l.property.1) m.property.1 he.1
  have hm := a.forest _ _ _ l.property.1 (drop m.property.1) he.2
  have h₁ := congrArg List.length hl
  have h₂ := congrArg List.length hm
  have hp := List.length_pos_iff.mpr l.property.2
  rw [List.length_dropLast] at h₁ h₂
  omega

def addr (L : Law c W) (z : Hue) (l : Path a i) :=
  L.bare.edgeWord (a.seen z i) (a.encode z i l.val)

theorem addr_inj (L : Law c W) (a : Net c W) (z : Hue) (i : ℕ) :
    Function.Injective (fun l : Path a i => addr L z l) := by
  intro l m h
  have he : a.encode z i l.val = a.encode z i m.val :=
    (L.bare.word_ports _ _).symm.trans ((congrArg (List.map Prod.fst) h).trans (L.bare.word_ports _ _))
  exact Subtype.ext (a.forest i _ _ l.property.1 m.property.1 ((walk_encode z l.property.1).symm.trans
    ((congrArg (a.walk z i) he).trans (walk_encode z m.property.1))))

/-- Agreement only on the real edges of this component. -/
def Linked (L : Law c W) (a : Net c W) (z : Hue) (i : ℕ) (u : Tape) (w : Labels.Ω) :=
  ∀ l : Path a i, w (addr L z l) = u (whereAt l)

theorem Linked.last (h : Linked L a z i u w) (hl : Reduced a.near i none (l++[j])) :
    w (L.bare.edgeWord (a.seen z i) (a.encode z i (l++[j]))) = u (key (l.getLastD i) j) := by
  simpa [addr,whereAt,List.getLastD_concat] using
    h ⟨l++[j],hl,by simp⟩

end
end Bethe.Net.Bond
