module

public import Capacity.Gates

/-! Local finite lookup from one-hot observations. Cost includes
comparison with each possible input tuple. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

def truthBit (p : Prop) : Bool := by classical exact decide p
@[simp] theorem truthBit_eq (p : Prop) : truthBit p = true ↔ p := by simp [truthBit]
theorem truthBit_ext {b : Bool} {p : Prop} (h : b = true ↔ p) : b = truthBit p := by
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_eq]
  exact h

namespace Gates
variable {U I Y : Type} {S : Wires U} {n : ℕ}

theorem all (s : Finset I) (p : I → U → Prop)
    (h : ∀ i ∈ s,Gates S n {fun u ↦ truthBit (p i u)}) :
    Gates S (s.card*(n+1)) {fun u ↦ truthBit (∀ i ∈ s,p i u)} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    simp only [notMem_empty,false_implies,implies_true]
    exact single (const _)
  | @insert i s hi ih =>
    let x := fun u ↦ truthBit (p i u)
    let y := fun u ↦ truthBit (∀ j ∈ s,p j u)
    have hx : Gates S n {x} := h i (mem_insert_self ..)
    have hy : Gates S (s.card*(n+1)) {y} := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    have hu : (fun u ↦ truthBit (∀ j ∈ insert i s,p j u)) = fun u ↦ x u && y u := by
      exact funext fun u ↦ Eq.symm (truthBit_ext (by simp [x,y]))
    rw [hu,card_insert_of_notMem hi]
    refine ((hx.both hy).seq (gate (x:=x) (y:=y) (Or.inl (Or.inr (Or.inl rfl)))
      (Or.inl (Or.inr (Or.inr rfl))) (const false) (fun a b _ ↦ a && b))).more ?_
    rw [Nat.succ_mul]
    omega

theorem any (s : Finset I) (p : I → U → Prop)
    (h : ∀ i ∈ s,Gates S n {fun u ↦ truthBit (p i u)}) :
    Gates S (s.card*(n+1)) {fun u ↦ truthBit (∃ i ∈ s,p i u)} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    simp only [notMem_empty,false_and,exists_false]
    exact single (const _)
  | @insert i s hi ih =>
    let x := fun u ↦ truthBit (p i u)
    let y := fun u ↦ truthBit (∃ j ∈ s,p j u)
    have hx : Gates S n {x} := h i (mem_insert_self ..)
    have hy : Gates S (s.card*(n+1)) {y} := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    have hu : (fun u ↦ truthBit (∃ j ∈ insert i s,p j u)) = fun u ↦ x u || y u := by
      exact funext fun u ↦ Eq.symm (truthBit_ext (by simp [x,y]))
    rw [hu,card_insert_of_notMem hi]
    refine ((hx.both hy).seq (gate (x:=x) (y:=y) (Or.inl (Or.inr (Or.inl rfl)))
      (Or.inl (Or.inr (Or.inr rfl))) (const false) (fun a b _ ↦ a || b))).more ?_
    rw [Nat.succ_mul]
    omega

variable [Fintype I] [DecidableEq I] [Fintype Y]

theorem lookup (v : U → I → Y) (f : (I → Y) → Bool)
    (h : ∀ i y,Known S (fun u ↦ truthBit (v u i = y))) :
    Gates S (Fintype.card (I → Y)*(Fintype.card I+1)) {fun u ↦ f (v u)} := by
  classical
  let s := univ.filter (fun y ↦ f y = true)
  let p := fun (y : I → Y) u ↦ ∀ i ∈ (univ : Finset I),v u i = y i
  have he (y : I → Y) : Gates S (Fintype.card I) {fun u ↦ truthBit (p y u)} := by
    have hh := all univ (fun i u ↦ v u i = y i) (fun i _ ↦ single (h i (y i)))
    rw [card_univ,zero_add,mul_one] at hh
    exact hh
  have hf (u : U) : f (v u) = truthBit (∃ y ∈ s,p y u) := by
    apply truthBit_ext
    constructor
    · exact fun h0 ↦ ⟨v u,mem_filter.mpr ⟨mem_univ _,h0⟩,fun _ _ ↦ rfl⟩
    rintro ⟨y,hy,hu⟩
    have eq : v u = y := funext fun i ↦ hu i (mem_univ i)
    rw [eq]
    exact (mem_filter.mp hy).2
  rw [funext hf]
  exact (any s p (fun y _ ↦ he y)).more (Nat.mul_le_mul_right _ (card_le_univ _))

end Gates
end
end Capacity

