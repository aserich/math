module

public import Capacity.Family

/-! Communication over the original memoryless channel with separate
encoders and a single tuple-valued decoder. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace MAC

abbrev Encoder {ι : Type} (X : ι → Type) (J : Type) (m : ι → ℕ) :=
  ∀ i,Bits (m i) → J → X i

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {X : ι → Type} [∀ i,Fintype (X i)] {m : ι → ℕ}

def input (E : Encoder X J m) (b : Net.Payload m) (j : J) : Input X :=
  fun i ↦ E i (b i) j

def physical (W : Ch (Input X)) (E : Encoder X J m) (b : Net.Payload m) :=
  FD.pi fun j ↦ W.law (input E b j)

def error (W : Ch (Input X)) (E : Encoder X J m) (read : (J → W.Y) → Net.Payload m) :=
  (FD.unif (Net.Payload m)).E fun b ↦ (physical W E b).E fun y ↦ flag (read y ≠ b)

omit [∀ i,Fintype (X i)] in
theorem error_nn (W : Ch (Input X)) (E : Encoder X J m) (read : (J → W.Y) → Net.Payload m) :
    0 ≤ error W E read := FD.nonneg _ fun _ ↦ FD.nonneg _ fun _ ↦ flag_nn _

namespace Family
variable (A : Family X) (R : ι → ℝ) (s : ℕ)

abbrev Book := (A.net s).Code (A.bits R s)
abbrev Data (Y : Type) := A.Time s → Y
abbrev Msg := Net.Payload (A.bits R s)

variable (C : A.Book R s) (W : Ch (Input X))

def encode : Encoder X (A.Time s) (A.bits R s) :=
  fun i b j ↦ A.U.map i (C.sender i b j.2) j.1

def addKnown (y : A.Data s W.Y) :
    (A.net s).Loc → (A.U.joint R W).Y :=
  fun l ↦ (A.U.P.other (active R) (C.input 0 l).1,fun j ↦ y (j,l))

def receive (r : (A.net s).Grid) (y : A.Data s W.Y) : A.Msg R s :=
  C.matched (A.U.joint R W) r (A.rounds s) (A.addKnown R s C W y)

omit [∀ i,Fintype (X i)] [DecidableEq ι] in
theorem inactive_bits (i : ι) (hi : i ∉ active R) : A.bits R s i = 0 := by
  have hn : R i ≤ 0 := not_lt.mp fun h ↦ hi (mem_filter.mpr ⟨mem_univ i,h⟩)
  exact Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)

omit [∀ i,Fintype (X i)] [DecidableEq ι] in
theorem known (l : (A.net s).Loc) (b : A.Msg R s) :
    A.U.P.other (active R) (C.input b l).1 = A.U.P.other (active R) (C.input 0 l).1 := by
  funext j
  have he : b j.val.1 = (0 : A.Msg R s) j.val.1 := by
    funext a
    exact (Nat.not_lt_zero a.val ((A.inactive_bits R s _ j.property) ▸ a.isLt)).elim
  exact congrArg (fun v ↦ C.sender j.val.1 v l j.val.2) he

omit [∀ i,Fintype (X i)] in
theorem channel (b : A.Msg R s) :
    (A.net s).channel (A.U.joint R W) (C.input b) =
    (physical W (A.encode R s C) b).map (A.addKnown R s C W) := by
  let k := fun (l : (A.net s).Loc) (j : Fin A.U.B) ↦
    W.law (input (A.encode R s C) b (j,l))
  let attach := fun (l : (A.net s).Loc) (u : Fin A.U.B → W.Y) ↦
    (A.U.P.other (active R) (C.input 0 l).1,u)
  have he (l : (A.net s).Loc) :
      (A.U.joint R W).law (C.input b l).1 = (FD.pi (k l)).map (attach l) := by
    apply FD.ext_E
    intro f
    refine (FD.tensor_E (FD.pure (A.U.P.other (active R) (C.input b l).1))
      (FD.pi (k l)) f).trans ?_
    rw [FD.pure_E,A.known R s C]
    exact (FD.map_E (FD.pi (k l)) (attach l) f).symm
  refine Eq.trans (congrArg FD.pi (funext he)) ?_
  refine Eq.trans (FD.pi_map (fun l ↦ FD.pi (k l)) attach).symm ?_
  have hp : physical W (A.encode R s C) b = (FD.pi fun l ↦ FD.pi (k l)).map FD.flatten :=
    (FD.pi_flat k).symm
  refine Eq.trans ?_ (congrArg (fun p ↦ p.map (A.addKnown R s C W)) hp.symm)
  exact (FD.map_map (FD.pi fun l ↦ FD.pi (k l)) FD.flatten (A.addKnown R s C W)).symm

omit [∀ i,Fintype (X i)] in
theorem error_eq (r : (A.net s).Grid) :
    error W (A.encode R s C) (A.receive R s C W r) =
    C.block (A.U.joint R W) (C.matched (A.U.joint R W) r (A.rounds s)) := by
  apply FD.agree
  intro b
  rw [A.channel R s C W,FD.map_E]
  rfl

end Family
end MAC
end
end Capacity

