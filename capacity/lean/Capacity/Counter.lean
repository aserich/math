module

public import Capacity.Lookup
public import Capacity.Estimate

/-! A unary counter for the empirical table. All tests are compiled
from Boolean gates, including the comparison of the count with zero. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Gates
variable {U Y : Type} {S : Wires U} {m n : ℕ}

open Classical in
def counts (p : Fin m → U → Prop) (s : Finset (Fin m)) (u : U) : ℕ :=
  ∑ j ∈ s,if p j u then 1 else 0

def state (p : Fin m → U → Prop) (s : Finset (Fin m)) (k : Fin (m+1)) :=
  fun u ↦ truthBit (counts p s u = k.val)

theorem counter (p : Fin m → U → Prop) (s : Finset (Fin m))
    (h : ∀ j,Gates S n {fun u ↦ truthBit (p j u)}) :
    Gates S (s.card*(n+(m+1))) (Set.range (state p s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    apply copy
    rintro _ ⟨k,rfl⟩
    exact Or.inr ⟨truthBit (0=k.val),by funext u;simp [state,counts]⟩
  | @insert j s hj ih =>
    let x := fun u ↦ truthBit (p j u)
    let T := S ∪ Set.range (state p s)
    let Q := T ∪ {x}
    have hs (k : Fin (m+1)) : Known Q (state p s k) :=
      left (Or.inl (Or.inr ⟨k,rfl⟩))
    have step (k : Fin (m+1)) : Gates Q 1 {state p (insert j s) k} := by
      let y := fun u ↦ truthBit (counts p s u+1 = k.val)
      have hy : Known Q y := by
        by_cases hk : k.val = 0
        · refine Or.inr ⟨false,funext fun u ↦ ?_⟩
          simp [y,truthBit,hk]
        let a : Fin (m+1) := ⟨k.val-1,by omega⟩
        have he : y = state p s a := by
          funext u
          exact congrArg truthBit (propext (by dsimp only [a];omega))
        rw [he]
        exact hs a
      let op := fun a b c : Bool ↦ if a then b else c
      have hh : state p (insert j s) k = fun u ↦ op (x u) (y u) (state p s k u) := by
        funext u
        by_cases hu : p j u
        · simp [op,x,y,state,counts,sum_insert hj,truthBit,hu,add_comm]
        simp [op,x,y,state,counts,sum_insert hj,truthBit,hu]
      rw [hh]
      exact gate (x:=x) new hy (hs k) op
    have hh := vector (state p (insert j s)) step
    rw [Fintype.card_fin,mul_one] at hh
    rw [card_insert_of_notMem hj,Nat.succ_mul]
    exact ih.seq (((h j).input Set.subset_union_left).seq hh)

theorem count_eq (v : U → Fin m → Y) (z : Y)
    (h : ∀ j,Gates S n {fun u ↦ truthBit (v u j = z)}) (k : Fin (m+1)) :
    Gates S (m*(n+(m+1))) {fun u ↦ truthBit (Training.count (v u) z = k.val)} := by
  have hc := counter (fun j u ↦ v u j = z) univ h
  rw [card_univ,Fintype.card_fin] at hc
  exact hc.output (Set.singleton_subset_iff.mpr ⟨k,rfl⟩)

theorem conj {a b : U → Prop} (x : Gates S n {fun u ↦ truthBit (a u)})
    (y : Gates S m {fun u ↦ truthBit (b u)}) :
    Gates S (n+m+1) {fun u ↦ truthBit (a u ∧ b u)} := by
  have he : (fun u ↦ truthBit (a u ∧ b u)) =
      fun u ↦ truthBit (a u) && truthBit (b u) :=
    funext fun _ ↦ (truthBit_ext (by simp)).symm
  rw [he]
  exact (x.both y).seq (gate (x:=fun u ↦ truthBit (a u)) (y:=fun u ↦ truthBit (b u))
    (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr rfl)))
    (const false) (fun u v _ ↦ u && v))

end Gates
end
end Capacity

