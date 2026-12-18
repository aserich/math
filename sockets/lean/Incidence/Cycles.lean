module
public import OnePool.Shannon
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
open Real Finset Filter Topology Selection
open scoped Classical
noncomputable section
namespace Codes.Parallel
variable {n : ℕ}
abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)
abbrev Word (n : ℕ) := Fin n → Bool


abbrev Root (e : Shuffle n) := Quotient (Relation.EqvGen.setoid fun i j => e i = j)
def orbit (e : Shuffle n) : Fin n → Root e := Quotient.mk _
local instance (e : Shuffle n) : Fintype (Root e) :=
  Fintype.ofSurjective (orbit e) Quotient.mk_surjective

def cycles (e : Shuffle n) := Fintype.card (Root e)

def steady (e : Shuffle n) (x : Word n) : Prop := ∀ i, x (e i) = x i
abbrev Steady (e : Shuffle n) := {x : Word n // steady e x}

def cycleWords (e : Shuffle n) : Steady e ≃ (Root e → Bool) where
  toFun x := Quotient.lift x.val (by
    intro i j h
    induction h with
    | rel a b h => exact (x.property a).symm.trans (congrArg x.val h)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
  invFun y := ⟨y ∘ orbit e,fun i =>
    congrArg y (Quotient.sound (Relation.EqvGen.symm i (e i) (Relation.EqvGen.rel _ _ rfl)))⟩
  left_inv _ := rfl
  right_inv y := by
    funext c
    obtain ⟨i,rfl⟩ := (show Function.Surjective (orbit e) from Quotient.mk_surjective) c
    rfl

theorem dimension (e : Shuffle n) : Fintype.card (Steady e) = 2 ^ cycles e := by
  rw [Fintype.card_congr (cycleWords e),Fintype.card_fun,Fintype.card_bool]
  rfl

def splice (e : Shuffle n) (j : Fin (n+1)) : Shuffle (n+1) :=
  Equiv.Perm.decomposeFin.symm (j,e)

theorem unchanged (e : Shuffle n) (j : Fin (n+1)) (x : Word (n+1)) :
    steady (splice e j) x ↔ x j = x 0 ∧ steady e (fun i => x i.succ) := by
  have hh (hx : x j = x 0) (i : Fin (n+1)) : x (Equiv.swap 0 j i) = x i := by
    rw [Equiv.swap_apply_def]
    split_ifs with h h'
    · rwa [h]
    · rw [h',hx]
    · rfl
  constructor
  · intro hx
    have hu : x j = x 0 := by simpa [splice] using hx 0
    exact ⟨hu,fun i => by simpa [splice,Equiv.Perm.decomposeFin_symm_apply_succ, hh hu] using hx i.succ⟩
  rintro ⟨h,hx⟩ i
  cases i using Fin.cases with
  | zero => simpa [splice] using h
  | succ i => simpa only [splice,Equiv.Perm.decomposeFin_symm_apply_succ,hh h] using hx i

def singleton (e : Shuffle n) : Steady (splice e 0) ≃ Bool × Steady e where
  toFun x := ⟨x.val 0,fun j => x.val j.succ,((unchanged e 0 _).mp x.property).2⟩
  invFun y := ⟨Fin.cons (α := fun _ => Bool) y.1 y.2.val,
    (unchanged e 0 _).mpr ⟨rfl,by simpa using y.2.property⟩⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.val)
  right_inv y := by ext i <;> simp

def joined (e : Shuffle n) (j : Fin n) : Steady (splice e j.succ) ≃ Steady e where
  toFun x := ⟨fun i => x.val i.succ,((unchanged e j.succ _).mp x.property).2⟩
  invFun y := ⟨Fin.cons (α := fun _ => Bool) (y.val j) y.val,
    (unchanged e j.succ _).mpr ⟨by simp,by simpa using y.property⟩⟩
  left_inv x := Subtype.ext (by
    change Fin.cons (α := fun _ => Bool) (x.val j.succ) (Fin.tail x.val) = x.val
    rw [((unchanged e j.succ _).mp x.property).1];exact Fin.cons_self_tail x.val)
  right_inv y := by ext i; simp

theorem new_cycle (e : Shuffle n) (j : Fin (n+1)) :
    cycles (splice e j) = cycles e + if j = 0 then 1 else 0 := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  dsimp only
  rw [← dimension,pow_add,← dimension]
  cases j using Fin.cases with
  | zero => simp [Fintype.card_congr (singleton e),Fintype.card_prod,Nat.mul_comm]
  | succ j => simp [Fintype.card_congr (joined e j)]

