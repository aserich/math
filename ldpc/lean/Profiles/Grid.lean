module
public import Profiles.Retain
public import Profiles.Rational

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]
variable [DecidableEq T] [Nonempty Q]

namespace Population
variable (P : Population T Q b)

def blankOwner (l : T) (p : Selection.Dist Q) : Owner T Q b :=
  ⟨⟨1,fun _ => l⟩,p,1,blank P.ge⟩

def blankCheck (l : T) : Check T Q b := ⟨⟨1,fun _ => l⟩,1,blank P.ge⟩

variable [Fintype T]

def grid (n : ℕ) (u : T → Selection.Dist Q) : Population T Q b where
  ge := P.ge
  left := P.left.pad n (fun l => P.blankOwner l (u l))
  right := P.right.pad n P.blankCheck
  pos l := by
    rw [P.left.quota_pad n (g := fun l => P.blankOwner l (u l)) (fun _ => rfl)]
    exact (P.pos l).trans (above n _)
  balance l := by
    rw [P.left.quota_pad n (g := fun l => P.blankOwner l (u l)) (fun _ => rfl),P.right.quota_pad n (g := P.blankCheck) (fun _ => rfl),P.balance]

omit [Nonempty Q] in
theorem grid_conv (u : ℕ → T → Selection.Dist Q) :
    Tendsto (fun n => P.grid n (u n)) atTop (𝓝 P) :=
  P.conv (P.left.pad_tendsto (fun n l => P.blankOwner l (u n l)) (fun _ _ => rfl))
    (P.right.pad_tendsto (fun _ => P.blankCheck) (fun _ _ => rfl))

omit [Nonempty Q] in
theorem realize (n) (u : T → Selection.Dist Q) :
    ∃ B : Packet T Q b, ∃ ht : B.active,
      B.pop P.ge ht (scale_pos n) = P.grid n u := by
  let a := fun l => P.blankOwner l (u l)
  have he := P.left.balanced n (g := a) (fun _ => rfl)
  have hf := P.right.balanced n (g := P.blankCheck) (fun _ => rfl)
  have hh : loadBy (Owner.toSlots ∘ P.left.labels n a) =
      loadBy (Check.toSlots ∘ P.right.labels n P.blankCheck) :=
    he.trans ((funext fun l => congrArg (target n) (P.balance l)).trans hf.symm)
  obtain ⟨B,hv,hr,ht⟩ := Packet.make _ _ hh
  have ha : B.active := fun l => by rw [ht,he];exact Nat.succ_pos _
  have aux {X Y A : Type} [Fintype X] [Fintype Y] (d : A → Slots T) {t : X → A} {r : Y → A}
      (h : count t = count r) : Stock.of d t (scale_pos n) = Stock.of d r (scale_pos n) := by
    unfold Stock.of
    congr 1
    rw [h]
  refine ⟨B,ha,?_⟩
  apply_fun Population.coords
  · exact Prod.ext (aux _ hv) (aux _ hr)
  · rintro ⟨_,i,j,_,_⟩ ⟨_,k,l,_,_⟩ g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    rfl

end Population

end
end Profiles

