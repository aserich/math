module

public import Capacity.Decision
public import Capacity.Lookup
public import Capacity.Achieve

/-! A Boolean circuit for the actual tuple decoder. Its only input is
the vector of physical channel output symbols in one-hot notation. -/
@[expose] public section
namespace Capacity
noncomputable section

def symbols (J Y : Type) : Wires (J → Y) :=
  {w | ∃ (j : J) (a : Y),w = fun y ↦ truthBit (y j = a)}

namespace MAC.Family

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]
  (A : Family X) (R : ι → ℝ) (s : ℕ)

def digits := A.U.P.factor + A.plan.overhead*2^s + 1
def leaves := A.U.P.growth^(A.rounds s)
def width := A.digits s * A.leaves s + 1
def entryCount := A.plan.size s * Fintype.card A.U.P.Visible * A.width s
def readCost (Y : Type) [Fintype Y] :=
  A.entryCount s * (Fintype.card (Fin A.U.B → Y)*(Fintype.card (Fin A.U.B)+1)) +
  Fintype.card (Index (A.bits R s))*Logic.compareCost (A.leaves s) (A.width s)

omit [∀ i,Fintype (X i)] in
theorem enough_digits : (A.net s).denominator ≤ 2^A.digits s := by
  refine (Nat.le_succ _).trans ((A.net s).denom_le.trans ?_)
  rw [digits,pow_succ,pow_add]
  exact (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=A.U.P.factor)).le
    (A.plan.size_high s)).trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

variable (C : A.Book R s) (W : Ch (Input X))

def tableEntry (l : (A.net s).Loc) (a : A.U.P.Visible) (z : Fin A.U.B → W.Y) : ℕ :=
  let Q := A.U.joint R W
  let r := (A.net s).rounded Q
  let cell := Q.quant A.U.P.resolution (A.U.P.other (active R) (C.input 0 l).1,z)
  (r a).count cell

def feed (y : A.Data s W.Y) : (A.net s).Inputs ℕ :=
  fun l a ↦ A.tableEntry R s C W l a (fun j ↦ y (j,l))

omit [∀ i,Fintype (X i)] in
theorem feed_le (l : (A.net s).Loc) (a : (A.net s).P.Visible) (y : A.Data s W.Y) :
    A.feed R s C W y l a ≤ 2^A.digits s :=
  (Freq.le _ _).trans (A.enough_digits s)

omit [∀ i,Fintype (X i)] in
theorem integer_read :
    A.read R s C W = (fun y ↦ C.arithmetic (A.rounds s) (A.feed R s C W y)) := by
  funext y
  let Q := A.U.joint R W
  exact C.integer_receiver (A.rounds s) ((A.net s).rounded Q)
    (fun l ↦ Q.quant A.U.P.resolution (A.addKnown R s C W y l))

omit [∀ i,Fintype (X i)] in
theorem circuit :
    Gates (symbols (A.Time s) W.Y) (A.readCost R s W.Y)
      (bitsOut (A.read R s C W)) := by
  rw [A.integer_read R s C W]
  let S := symbols (A.Time s) W.Y
  let I := ((A.net s).Loc × A.U.P.Visible) × Fin (A.width s)
  let bit := fun (i : I) (y : A.Data s W.Y) ↦
    Logic.digit i.2.val (A.feed R s C W y i.1.1 i.1.2)
  have hi (i : I) : Gates S
      (Fintype.card (Fin A.U.B → W.Y)*(Fintype.card (Fin A.U.B)+1)) {bit i} :=
    Gates.lookup (fun (y : A.Data s W.Y) j ↦ y (j,i.1.1))
      (fun z ↦ Logic.digit i.2.val (A.tableEntry R s C W i.1.1 i.1.2 z))
      (fun j a ↦ Or.inl ⟨(j,i.1.1),a,rfl⟩)
  have he : Fintype.card I = A.entryCount s := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin];rfl
  have ht := Gates.vector bit hi
  rw [he] at ht
  have hr (l : (A.net s).Loc) (v : (A.net s).P.Visible) :
      Logic.Ready (S ∪ Set.range bit) (A.width s)
        (fun y ↦ A.feed R s C W y l v) :=
    fun j hj ↦ Or.inl (Or.inr ⟨((l,v),⟨j,hj⟩),rfl⟩)
  exact ht.seq (C.decisions (A.rounds s)
    (show 0 < A.digits s from Nat.succ_pos _) (Nat.lt_succ_self _)
    (A.feed R s C W) (A.feed_le R s C W) hr)

end MAC.Family
end
end Capacity

