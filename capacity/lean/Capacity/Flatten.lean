module

public import Capacity.Block

/-! Reindex the product space to expose ordinary channel uses.
No hidden labels or random coins are supplied to the receiver. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace FD
variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

theorem pi_join_E (p : I → FD A) (q : I → A → FD B) (f : (I → A) → (I → B) → ℝ) :
    (pi fun i ↦ (p i).join (q i)).E (fun w ↦ f (fun i ↦ (w i).1) (fun i ↦ (w i).2)) =
    (pi p).E fun a ↦ (pi fun i ↦ q i (a i)).E (f a) := by
  have h := congrArg (fun r ↦ r.E (fun u ↦ f u.1 u.2)) (pi_join p q)
  rw [map_E,join_E] at h
  exact h.symm

def flatten (a : I → J → A) (j : J × I) := a j.2 j.1
def flat : (I → J → A) ≃ (J × I → A) :=
  ⟨flatten,fun x i j ↦ x (j,i),fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem pi_flat (p : I → J → FD A) :
    (pi fun i ↦ pi (p i)).map flatten =
    pi fun j : J × I ↦ p j.2 j.1 := by
  change (pi fun i ↦ pi (p i)).map flat = _
  ext x
  obtain ⟨a,rfl⟩ := (flat (A:=A) (I:=I) (J:=J)).surjective x
  rw [map_apply_inj _ _ (flat (A:=A) (I:=I) (J:=J)).injective,pi_apply,pi_apply]
  simp only [pi_apply,Fintype.prod_prod_type]
  exact prod_comm

theorem pi_flat_E (p : I → J → FD A) (f : (J × I → A) → ℝ) :
    (pi fun i ↦ pi (p i)).E (fun a ↦ f (flatten a)) =
    (pi fun j : J × I ↦ p j.2 j.1).E f := by
  rw [← map_E _ flatten,pi_flat]

end FD

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι) (Q : Ch N.P.Visible)

def channel (w : N.Sheet) : FD (N.Loc → Q.Y) :=
  FD.pi fun l ↦ Q.law (w l).1

theorem product_law (f : N.Keys → N.Sheet → (N.Loc → Q.Y) → ℝ) :
    (N.space Q).E (fun x ↦ f (N.keys Q x) (N.sheet Q x) (N.data Q x)) =
    (FD.unif N.Keys).E fun K ↦ (FD.unif N.Sheet).E fun w ↦
      (N.channel Q w).E (f K w) := by
  let g (K : N.Keys) (a : N.Loc → N.P.Batch × Q.Y) :=
    f K (fun l ↦ (a l).1) (fun l ↦ (a l).2)
  refine (FD.pi_join_E (fun _ : N.H.G ↦ FD.unif N.Key)
    (fun _ _ ↦ FD.pi fun _ : N.F.Z ↦ N.tableLaw Q)
    (fun K a ↦ g K (FD.flatten a))).trans ?_
  rw [FD.unif_pi]
  apply FD.agree
  intro K
  refine (FD.pi_flat_E (fun _ : N.H.G ↦ fun _ : N.F.Z ↦ N.tableLaw Q) (g K)).trans ?_
  refine (FD.pi_join_E (fun _ : N.Loc ↦ FD.unif N.P.Batch)
    (fun _ w ↦ Q.law w.1) (f K)).trans ?_
  rw [FD.unif_pi]
  rfl

end Net
end
end Capacity

