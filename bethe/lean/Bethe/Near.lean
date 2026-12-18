module
public import Bethe.Graph

@[expose] public section
namespace Bethe
noncomputable section
open Finset
open scoped Classical

/-- Reachability in at most the given number of steps. -/
inductive Near {I : Type} (A : I → I → Prop) (x : I) : ℕ → I → Prop
  | self (n : ℕ) : Near A x n x
  | hop {n : ℕ} {y z : I} (h : Near A x n y) (e : A y z) : Near A x (n+1) z

variable {I J : Type} {A : I → I → Prop} {B : J → J → Prop}
  {x y z : I} {u v : J} {k l m n : ℕ}

theorem Near.one (h : A x y) : Near A x 1 y := .hop (.self 0) h

theorem Near.zero (h : Near A x 0 y) : x = y := by cases h; rfl

theorem Near.mono (h : Near A x k y) (e : k ≤ l) : Near A x l y := by
  induction h generalizing l with
  | self => exact .self _
  | hop _ h ih =>
    cases l with
    | zero => omega
    | succ l => exact (ih (Nat.le_of_succ_le_succ e)).hop h

theorem Near.trans (h : Near A x k y) (h' : Near A y l z) : Near A x (k+l) z := by
  induction h' with
  | self => exact h.mono (Nat.le_add_right ..)
  | hop _ e ih => exact ih.hop e

theorem Near.symm (h : Near A x k y) (hs : ∀ a b, A a b → A b a) : Near A y k x := by
  induction h with
  | self => exact .self _
  | hop _ e ih =>
    exact ((Near.one (hs _ _ e)).trans ih).mono (Nat.add_comm ..).le

theorem Near.map (h : Near A x k y) {f : I → J}
    (he : ∀ i j, A i j → B (f i) (f j)) : Near B (f x) k (f y) := by
  induction h with
  | self => exact .self _
  | hop _ e ih => exact ih.hop (he _ _ e)

variable [Fintype I] [Fintype J]

def region (A : I → I → Prop) (x : I) (n : ℕ) := univ.filter (Near A x n)

@[simp] theorem mem_region : y ∈ region A x n ↔ Near A x n y := by simp [region]

end
end Bethe
