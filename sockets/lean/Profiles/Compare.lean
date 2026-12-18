module
public import Profiles.Model

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {Z W P R : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [Fintype I] [Fintype J]
  {a : X → Owner T Q b} {r : Y → Check T Q b}
  {a' : Z → Owner T Q b} {r' : W → Check T Q b}

/-- Aligned copies. The common index type I can include any sublist. -/
structure Match (a : X → A) (a' : Z → A) (I : Type) where
  left : I ↪ X
  right : I ↪ Z
  eq : ∀ i, a (left i) = a' (right i)

namespace Quantity

theorem compare (q : Quantity) (f : Places (X := X) r) (g : Places (X := Z) r')
    (v : Match a a' I) (w : Match r r' J)
    (h : ∀ j, ∀ i, ∃ t, f (w.left j) i = v.left t ∧
      ∀ l : Fin (r' (w.right j)).degree, l.val = i.val → g (w.right j) l = v.right t) :
    |q.fixed a r f - q.fixed a' r' g| ≤
      4*b*((Fintype.card X:ℝ) + Fintype.card Z - 2*Fintype.card I +
        (Fintype.card Y + (Fintype.card W:ℝ) - 2*Fintype.card J)) := by
  classical
  choose D hD hD' using fun j => shared_check (w.eq j) v.left v.right (h j)
  have hl := q.submodel a r f v.left w.left D hD
  have hr := q.submodel a' r' g v.right w.right D hD'
  simp_rw [v.eq] at hl
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hr).trans_eq (by ring))

end Quantity

omit [Fintype X] [DecidableEq X] [DecidableEq Z] in
theorem match_sub {p : X → A} {q : Z → A} (s : Finset X)
    (h : ∀ a, count (fun i : s => p i) a ≤ count q a) :
    ∃ v : Match p q s, ∀ i, v.left i = i.val := by
  obtain ⟨g⟩ := includes h
  exact ⟨⟨⟨Subtype.val,Subtype.val_injective⟩,g.use,fun i => (g.same i).symm⟩,fun i => rfl⟩

namespace Match

def part {p : X → A} {q : Z → A} (v : Match p q I) (i : J ↪ I) : Match p q J :=
  ⟨i.trans v.left,i.trans v.right,fun j => v.eq (i j)⟩

end Match

end
end Profiles

