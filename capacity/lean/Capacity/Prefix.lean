module

public import Capacity.Robust
public import Capacity.Achieve

/-! Known training symbols are sent through the physical channel.
The factorization below includes their randomness and that of the data. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace FD

variable {I J Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Y] [Fintype Z]

theorem pi_sum_E (p : I ⊕ J → FD Y) (f : (I → Y) → (J → Y) → ℝ) :
    (pi p).E (fun y ↦ f (y ∘ Sum.inl) (y ∘ Sum.inr)) =
    (pi fun i ↦ p (.inl i)).E fun x ↦ (pi fun j ↦ p (.inr j)).E (f x) := by
  let e := Equiv.sumArrowEquivProdArrow I J Y
  have he : (pi p).map e =
      (pi fun i ↦ p (.inl i)).tensor (pi fun j ↦ p (.inr j)) := by
    ext z
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [map_apply_inj _ e e.injective,pi_apply,Fintype.prod_sum_type]
    rfl
  change (pi p).E (fun y ↦ f (e y).1 (e y).2) = _
  rw [← map_E _ e (fun v ↦ f v.1 v.2),he,tensor_E]

theorem regroup (p : I → J → FD Y) (f : I → (J → Y) → Z) :
    (pi fun v : J × I ↦ p v.2 v.1).map (fun y i ↦ f i fun j ↦ y (j,i)) =
    pi fun i ↦ (pi (p i)).map (f i) := by
  rw [← pi_flat p,map_map]
  exact pi_map (fun i ↦ pi (p i)) f

theorem prefix_law (p : I → J → FD Y) (d : I → Z) (m : ℕ) :
    (pi fun v : (J × Fin m) × I ↦ p v.2 v.1.1).map
      (fun y i (k : Fin m) ↦ (d i,fun j ↦ y ((j,k),i))) =
      Training.law (fun i ↦ (pure (d i)).tensor (pi (p i))) m := by
  let F := fun (i : I) (y : J × Fin m → Y) (k : Fin m) ↦ (d i,fun j ↦ y (j,k))
  refine Eq.trans (regroup (fun i (v : J × Fin m) ↦ p i v.1) F) ?_
  apply congrArg pi
  funext i
  refine Eq.trans (regroup (fun _ : Fin m ↦ p i) (fun _ y ↦ (d i,y))) ?_
  apply congrArg pi
  funext k
  apply ext_E
  intro f
  rw [map_E,tensor_E,pure_E]

end FD

namespace MAC

abbrev Table {ι : Type} (X : ι → Type) (Y : Type) [Fintype Y] := Input X → FD Y

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    {Y : Type} [Fintype Y] [Nonempty Y]

namespace Family
variable (A : Family X) (R : ι → ℝ) (s : ℕ) (Z : Type) [Fintype Z]
abbrev Obs := (A.U.P.Other (active R) → B₂) × (Fin A.U.B → Z)
def pilots := (A.net s).repeats (A.rounds s) s (A.Obs R Z)
instance [Nonempty Z] : NeZero (A.pilots R s Z) := inferInstanceAs
  (NeZero ((A.net s).repeats (A.rounds s) s (A.Obs R Z)))

abbrev TrainingTime := (Fin A.U.B × Fin (A.pilots R s Z)) × A.U.P.Visible
abbrev Entire := A.TrainingTime R s Z ⊕ A.Time s
def symbolsSent := Fintype.card (A.Entire R s Z)
def pilot (i : ι) (j : A.TrainingTime R s Z) :=
  A.U.map i (A.U.P.pack j.2 i) j.1.1

variable (C : A.Book R s)
def write : Encoder X (A.Entire R s Z) (A.bits R s) :=
  fun i b ↦ Sum.elim (A.pilot R s Z i) (A.encode R s C i b)

def record (y : A.TrainingTime R s Z → Z) :
    Net.Code.Record (A.net s) (A.Obs R Z) (A.rounds s) s :=
  fun a k ↦ (A.U.P.other (active R) a,fun j ↦ y ((j,k),a))

def data (y : A.Data s Z) (l : (A.net s).Loc) : A.Obs R Z :=
  (A.U.P.other (active R) (C.input 0 l).1,fun j ↦ y (j,l))

def learn [Nonempty Z] (y : A.Entire R s Z → Z) : A.Msg R s :=
  C.train (A.rounds s) s (A.record R s Z (y ∘ Sum.inl)) (A.data R s Z C (y ∘ Sum.inr))

def trueLaw (w : Table X Y) : A.U.P.Visible → FD (A.Obs R Y) :=
  (A.U.joint R (Ch.table w)).law

omit [Nonempty Y] in
theorem pilot_law (w : Table X Y) :
    (FD.pi fun v : A.TrainingTime R s Y ↦ w (fun i ↦ A.pilot R s Y i v)).map
      (A.record R s Y) = Training.law (A.trueLaw R w) (A.pilots R s Y) :=
  FD.prefix_law (fun a j ↦ w (fun i ↦ A.U.map i (A.U.P.pack a i) j))
    (A.U.P.other (active R)) (A.pilots R s Y)

end Family
end MAC
end
end Capacity

