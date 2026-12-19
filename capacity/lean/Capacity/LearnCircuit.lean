module

public import Capacity.Learning
public import Capacity.Select
public import Capacity.Encoder

/-! A circuit for the pilot-assisted sum-product decoder. Its only
input consists of one-hot encodings of received channel symbols. -/
@[expose] public section
namespace Capacity
open Training
noncomputable section

namespace MAC.Family

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    (A : Family X) (R : ι → ℝ) (s : ℕ) (Y : Type) [Fintype Y] (C : A.Book R s)

def tupleCost := Fintype.card (Fin A.U.B → Y)*(Fintype.card (Fin A.U.B)+1)
def learnedEntryCost :=
  Gates.selectCost (Fintype.card A.U.P.Visible) (Fintype.card (A.Obs R Y))
    (A.pilots R s Y) (A.tupleCost Y) (A.tupleCost Y)
def learnCost :=
  A.entryCount s*A.learnedEntryCost R s Y +
  Fintype.card (Index (A.bits R s))*Logic.compareCost (A.leaves s) (A.width s)

abbrev Received := A.Entire R s Y → Y
abbrev Hist := A.U.P.Visible → Freq (A.Obs R Y) (A.pilots R s Y)
def sampled (y : A.Received R s Y) := A.record R s Y (y ∘ Sum.inl)

theorem sample_test (a : A.U.P.Visible) (k : Fin (A.pilots R s Y)) (z : A.Obs R Y) :
    Gates (symbols (A.Entire R s Y) Y) (A.tupleCost Y)
      {fun y ↦ truthBit (A.sampled R s Y y a k = z)} :=
  Gates.lookup (fun (y : A.Received R s Y) j ↦ y (.inl ((j,k),a)))
    (fun u ↦ truthBit ((A.U.P.other (active R) a,u) = z))
    (fun j b ↦ Or.inl ⟨.inl ((j,k),a),b,rfl⟩)

theorem pilot_encoder [∀ i,Fintype (X i)] (i : ι) :
    Gates (payloadWires (A.bits R s i)) (A.writeCost R s i)
      (Set.range fun z : A.Entire R s Y × X i ↦
        fun x ↦ truthBit (A.write R s Y C i x z.1 = z.2)) := by
  refine (A.write_circuit R s C i).seq (Gates.copy ?_)
  rintro _ ⟨⟨j|j,a⟩,rfl⟩
  · exact Or.inr ⟨truthBit (A.pilot R s Y i j = a),rfl⟩
  exact Or.inl (Or.inr ⟨(j,a),rfl⟩)

variable [Nonempty Y]
def digitEntry (l : (A.net s).Loc) (a : A.U.P.Visible)
    (b : A.Hist R s Y) (z : Fin A.U.B → Y) : ℕ :=
  let Q := Ch.table fun v ↦ smooth ((A.net s).accuracy (A.rounds s)) (b v)
  let r := (A.net s).rounded Q
  let cell := Q.quant A.U.P.resolution (A.U.P.other (active R) (C.input 0 l).1,z)
  (r a).count cell

def load (y : A.Received R s Y) : (A.net s).Inputs ℕ :=
  fun l a ↦ A.digitEntry R s Y C l a (Gates.summarize (A.sampled R s Y) y)
    (fun j ↦ y (.inr (j,l)))

theorem load_le (l : (A.net s).Loc) (a : A.U.P.Visible) (y : A.Received R s Y) :
    A.load R s Y C y l a ≤ 2^A.digits s := (Freq.le _ _).trans (A.enough_digits s)

theorem load_entry (l : (A.net s).Loc) (a : A.U.P.Visible) (j : ℕ) :
    Gates (symbols (A.Entire R s Y) Y) (A.learnedEntryCost R s Y)
      {fun y ↦ Logic.digit j (A.load R s Y C y l a)} := by
  let f := fun (b : A.Hist R s Y) (y : A.Received R s Y) ↦
    Logic.digit j (A.digitEntry R s Y C l a b (fun k ↦ y (.inr (k,l))))
  refine Gates.by_hist (A.sampled R s Y) (A.sample_test R s Y) f (k:=A.tupleCost Y) ?_
  intro b
  exact Gates.lookup (fun (y : A.Received R s Y) k ↦ y (.inr (k,l)))
    (fun z ↦ Logic.digit j (A.digitEntry R s Y C l a b z))
    (fun k v ↦ Or.inl ⟨.inr (k,l),v,rfl⟩)

theorem learned_integer :
    A.learn R s Y C = (fun y ↦ C.arithmetic (A.rounds s) (A.load R s Y C y)) := by
  funext y
  let Q := Ch.table (estimate ((A.net s).accuracy (A.rounds s)) (A.sampled R s Y y))
  exact C.integer_receiver (A.rounds s) ((A.net s).rounded Q) (fun l ↦
    Q.quant A.U.P.resolution (A.data R s Y C (y ∘ Sum.inr) l))

theorem learned_circuit :
    Gates (symbols (A.Entire R s Y) Y) (A.learnCost R s Y)
      (bitsOut (A.learn R s Y C)) := by
  rw [A.learned_integer R s Y C]
  let S := symbols (A.Entire R s Y) Y
  let I := ((A.net s).Loc × A.U.P.Visible) × Fin (A.width s)
  let bit := fun (i : I) (y : A.Received R s Y) ↦
    Logic.digit i.2.val (A.load R s Y C y i.1.1 i.1.2)
  have he : Fintype.card I = A.entryCount s := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin];rfl
  have ht := Gates.vector bit fun i ↦ A.load_entry R s Y C i.1.1 i.1.2 i.2.val
  rw [he] at ht
  have hr (l : (A.net s).Loc) (v : (A.net s).P.Visible) :
      Logic.Ready (S ∪ Set.range bit) (A.width s)
        (fun y ↦ A.load R s Y C y l v) :=
    fun j hj ↦ Or.inl (Or.inr ⟨((l,v),⟨j,hj⟩),rfl⟩)
  exact ht.seq (C.decisions (A.rounds s)
    (show 0 < A.digits s from Nat.succ_pos _) (Nat.lt_succ_self _)
    (A.load R s Y C) (A.load_le R s Y C) hr)

end MAC.Family
end
end Capacity

