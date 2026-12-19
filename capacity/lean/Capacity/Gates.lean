module

public import Capacity.Local

/-! A circuit judgement with two free constants and truth tables of
fan-in at most three. A parallel composition pays the sum of the gate
counts. A sequential composition permits arbitrary reuse of earlier wires. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

abbrev Wires (U : Type) := Set (U → Bool)

def Known {U : Type} (S : Wires U) (x : U → Bool) : Prop :=
  x ∈ S ∨ ∃ b : Bool, x = fun _ ↦ b

inductive Gates {U : Type} : Wires U → ℕ → Wires U → Prop
  | copy {S T} (h : ∀ x ∈ T, Known S x) : Gates S 0 T
  | gate {S : Wires U} {x y z : U → Bool}
      (hx : Known S x) (hy : Known S y) (hz : Known S z) (op : Bool → Bool → Bool → Bool) :
      Gates S 1 {fun u ↦ op (x u) (y u) (z u)}
  | seq {S T V : Wires U} {n m} (a : Gates S n T) (b : Gates (S ∪ T) m V) :
      Gates S (n+m) V
  | both {S T V : Wires U} {n m} (a : Gates S n T) (b : Gates S m V) : Gates S (n+m) (T ∪ V)
  | relax {S S' T T' : Wires U} {n m} (a : Gates S n T)
      (hs : S ⊆ S') (ht : T' ⊆ T) (hn : n ≤ m) : Gates S' m T'

namespace Gates
variable {U I : Type} {S T V : Wires U} {m n : ℕ}

theorem more (h : Gates S n T) (he : n ≤ m) : Gates S m T := h.relax le_rfl le_rfl he
theorem output (h : Gates S n T) (he : V ⊆ T) : Gates S n V := h.relax le_rfl he le_rfl
theorem input (h : Gates S n T) (he : S ⊆ V) : Gates V n T := h.relax he le_rfl le_rfl

theorem single {x : U → Bool} (h : Known S x) : Gates S 0 {x} := by
  apply copy
  rintro y rfl
  exact h

theorem parallel (s : Finset I) (f : I → Wires U) (h : ∀ i ∈ s,Gates S n (f i)) :
    Gates S (s.card*n) {w | ∃ i ∈ s,w ∈ f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [card_empty,zero_mul];apply copy;simp
  | @insert i s hi ih =>
    refine ((h i (mem_insert_self ..)).both
      (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))).relax le_rfl ?_ ?_
    · rintro w ⟨j,hj,he⟩
      rcases mem_insert.mp hj with rfl|hs
      · exact Or.inl he
      exact Or.inr ⟨j,hs,he⟩
    rw [card_insert_of_notMem hi,add_mul,one_mul,add_comm]

theorem vector [Fintype I] (x : I → U → Bool) (h : ∀ i,Gates S n {x i}) :
    Gates S (Fintype.card I*n) (Set.range x) := by
  refine (parallel univ (fun i ↦ {x i}) (fun i _ ↦ h i)).relax le_rfl ?_ (by simp)
  rintro _ ⟨i,rfl⟩
  exact ⟨i,mem_univ _,rfl⟩

theorem mono {x : U → Bool} (h : Known S x) (he : S ⊆ T) : Known T x :=
  h.imp_left (fun hx ↦ he hx)

theorem left {x : U → Bool} (h : Known S x) : Known (S ∪ T) x :=
  mono h Set.subset_union_left
theorem right {x : U → Bool} (h : Known T x) : Known (S ∪ T) x :=
  mono h Set.subset_union_right
theorem new {x : U → Bool} : Known (S ∪ {x}) x := Or.inl (Or.inr rfl)
theorem const (b : Bool) : Known S (fun _ ↦ b) := Or.inr ⟨b,rfl⟩

end Gates

namespace Logic

def digit : ℕ → ℕ → Bool
  | 0 => fun x ↦ decide (x%2 = 1)
  | i+1 => fun x ↦ digit i (x/2)

def sumBit (a b c : Bool) := decide ((a.toNat+b.toNat+c.toNat)%2 = 1)
def carry (a b c : Bool) := decide (2 ≤ a.toNat+b.toNat+c.toNat)
def borrow (a b c : Bool) := decide (a.toNat < b.toNat+c.toNat)

theorem int_decide (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by split <;> simp_all

theorem low (x : ℕ) : (digit 0 x).toNat = x%2 := by
  simp [digit,int_decide]
  split <;> omega

theorem first (x y : ℕ) (c : Bool) :
    sumBit (digit 0 x) (digit 0 y) c = digit 0 (x+y+c.toNat) := by
  rw [sumBit,low,low]
  simp only [digit,decide_eq_decide]
  omega

theorem halves (x y : ℕ) (c : Bool) :
    (x+y+c.toNat)/2 = x/2+y/2+(carry (digit 0 x) (digit 0 y) c).toNat := by
  rw [carry,low,low]
  cases c <;> simp only [Bool.toNat_false,Bool.toNat_true,int_decide] <;> split <;> omega

theorem compare (x y : ℕ) (c : Bool) :
    decide (x < y+c.toNat) =
    decide (x/2 < y/2+(borrow (digit 0 x) (digit 0 y) c).toNat) := by
  rw [borrow,low,low]
  cases c <;> simp only [decide_eq_decide,Bool.toNat_false,Bool.toNat_true,
    int_decide] <;> split <;> omega

theorem double (x : ℕ) (i : ℕ) : digit (i+1) (2*x) = digit i x := by
  change digit i (2*x/2) = _
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem select (x : ℕ) (c : Bool) (i : ℕ) :
    digit i (if c then x else 0) = (c && digit i x) := by
  cases c with
  | true => simp
  | false =>
    suffices h : digit i 0 = false by simpa
    induction i with
    | zero => rfl
    | succ i ih => rw [digit];exact ih

end Logic
end
end Capacity

