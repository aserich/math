module

public import Capacity.Cost

/-! A quadratic-size Boolean circuit for each sender. Its only inputs
are the sender's own payload bits. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

def payloadWires (m : ℕ) : Wires (Bits m) := Set.range fun j ↦ fun x : Bits m ↦ binary (x j)

namespace Gates

theorem affine {m : ℕ} (d : B₂) (s : Finset (Fin m)) (p : Fin m → B₂) :
    Gates (payloadWires m) s.card
      {fun x ↦ binary (d+∑ j ∈ s,if x j = 1 then p j else 0)} := by
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,sum_empty];exact single (const _)
  | @insert j s hj ih =>
    let f := fun x : Bits m ↦ d+∑ k ∈ s,if x k = 1 then p k else 0
    let op := fun a b _ : Bool ↦ binary ((if a then 1 else 0)+(if b then p j else 0))
    let g := fun x : Bits m ↦ binary (f x)
    have h : Gates (payloadWires m ∪ {g}) 1 {fun x ↦ op (g x) (binary (x j)) false} :=
      gate (S:=payloadWires m ∪ {g}) (x:=g) (y:=fun x ↦ binary (x j))
        new (left (Or.inl ⟨j,rfl⟩)) (const false) op
    have hu (x : Bits m) :
        binary (d+∑ k ∈ insert j s,if x k = 1 then p k else 0) = op (g x) (binary (x j)) false := by
      rw [sum_insert hj,add_comm (if x j = 1 then p j else 0),← add_assoc]
      change binary (f x+_) = _
      have hv : (if binary (f x) then (1:B₂) else 0) = f x :=
        (by decide : ∀ b : B₂,(if binary b then (1:B₂) else 0) = b) _
      simp only [op,g,hv]
      simp only [binary,decide_eq_true_eq]
    rw [funext hu,card_insert_of_notMem hj]
    exact ih.seq h

end Gates

namespace MAC.Family

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i,Fintype (X i)]
  (A : Family X) (R : ι → ℝ) (s : ℕ) (C : A.Book R s) (i : ι)

def writeCost :=
  A.uses s * Fintype.card (X i) * (A.U.P.n i*2*(A.bits R s i + 1)+
    2^A.U.P.n i*(A.U.P.n i+1))

omit [∀ i,Fintype (X i)] in
theorem label_circuit (l : (A.net s).Loc) (j : Fin (A.U.P.n i)) (b : B₂) :
    Gates (payloadWires (A.bits R s i)) (A.bits R s i+1)
      {fun x ↦ truthBit (C.sender i x l j = b)} := by
  have he (x : Bits (A.bits R s i)) :
      C.sender i x l j = (C.d l).1 ⟨i,j⟩ +
        ∑ k,if x k = 1 then (C.gen i).col k (l,.inl j) else 0 := by
    change (C.d l).1 ⟨i,j⟩ + (C.gen i).encode x (l,.inl j) = _
    rw [Binary.Generator.encode,Finset.sum_apply]
    exact congrArg (_ + ·) (Fintype.sum_congr _ _ fun k ↦ by split <;> rfl)
  let op := fun z _ _ : Bool ↦ truthBit ((if z then (1:B₂) else 0) = b)
  have hc := Gates.affine (m:=A.bits R s i) ((C.d l).1 ⟨i,j⟩) univ
    (fun k ↦ (C.gen i).col k (l,.inl j))
  rw [card_univ,Fintype.card_fin] at hc
  simp_rw [← he] at hc
  have hv (x : Bits (A.bits R s i)) :
      truthBit (C.sender i x l j = b) = op (binary (C.sender i x l j)) false false := by
    unfold op
    rw [(by decide : ∀ v : B₂,(if binary v then (1:B₂) else 0) = v) _]
  rw [funext hv]
  exact hc.seq (Gates.gate Gates.new (Gates.const false) (Gates.const false) op)

theorem write_circuit :
    Gates (payloadWires (A.bits R s i)) (A.writeCost R s i)
      (Set.range fun z : A.Time s × X i ↦
        fun x ↦ truthBit (A.encode R s C i x z.1 = z.2)) := by
  let S := payloadWires (A.bits R s i)
  let n := A.U.P.n i
  have hh (z : A.Time s × X i) :
      Gates S (n*2*(A.bits R s i+1)+2^n*(n+1))
        {fun x ↦ truthBit (A.encode R s C i x z.1 = z.2)} := by
    let bit := fun w : Fin n × B₂ ↦ fun x ↦ truthBit (C.sender i x z.1.2 w.1 = w.2)
    have h := Gates.vector bit fun w ↦ A.label_circuit R s C i z.1.2 w.1 w.2
    rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card B₂ = 2 from Fintype.card_fin _] at h
    let v := fun x ↦ C.sender i x z.1.2
    let u := fun a : Bits n ↦ truthBit (A.U.map i a z.1.1 = z.2)
    have hw (j : Fin n) (b : B₂) :
        Known (S ∪ Set.range bit) (fun x ↦ truthBit (v x j = b)) :=
      Or.inl (Or.inr ⟨(j,b),rfl⟩)
    have hk := Gates.lookup v u hw
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hk
    exact h.seq hk
  have hi := Gates.vector _ hh
  rw [Fintype.card_prod,A.card_time] at hi
  exact hi

theorem write_quadratic :
    A.writeCost R s i ≤ A.uses s^2 *
    (Fintype.card (X i) * (A.U.P.n i*2*(⌈R i⌉₊+1)+2^A.U.P.n i*(A.U.P.n i+1))) := by
  have he : A.bits R s i ≤ A.uses s*⌈R i⌉₊ := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil (R i))
      (Nat.cast_nonneg (α:=ℝ) (A.uses s))
    rw [← Nat.cast_mul] at hh
    exact (Nat.floor_mono hh).trans_eq (Nat.floor_natCast _)
  have hu : A.bits R s i+1 ≤ A.uses s*(⌈R i⌉₊+1) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add he (A.uses_pos s)
  let c := 2^A.U.P.n i*(A.U.P.n i+1)
  have hv := Nat.le_mul_of_pos_left c (A.uses_pos s)
  unfold writeCost
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left (A.U.P.n i*2) hu) hv)).trans_eq ?_
  unfold c
  ring

end MAC.Family
end
end Capacity

