module

public import Capacity.PinnedTree

/-! Reinstating the last incoming message refines the decision experiment. -/
@[expose] public section
namespace Capacity
noncomputable section


theorem Ch.full_site {A I : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : FD A) (t : A → B₂) (L : Ch A) (s : I → A → B₂) (x : I → BC) (j : I) :
    focus p t (rest L s x j) ≤ focus p t (held L s x) :=
  focus_mono p t ((left _ _).trans (split_forward L s x j))

namespace Net.Reveal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Net ι}
    (S : N.Reveal) (K : N.Keys) (Q : Ch N.P.Visible)

def completeTree : ℕ → N.TreeList
  | 0 => S.tree K Q 0
  | t+1 => fun l i q a ↦
    let y := answers K (S.tree K Q t)
    if N.F.free l.1 then
      if q then Ch.focus N.P.prior (N.P.read (N.P.socket i a))
        (Ch.held (S.visible Q l) N.P.read (fun k ↦ y l k.1.1 true (k.1.2,k.2)))
      else
        let m := (N.P.split i a).1
        Ch.focus fair id (Ch.held (S.hidden l ⟨i,m⟩) (fun _ : N.P.Inner ↦ id)
          fun k ↦ y l i false ((N.P.split i).symm (m,k)))
    else Ch.full B₂

theorem restore (t : ℕ) : S.tree K Q t ≤ S.completeTree K Q t := by
  cases t with
  | zero => exact le_rfl
  | succ t =>
    let y := answers K (S.tree K Q t)
    intro l i q a
    simp only [tree,completeTree]
    split
    · split
      · exact Ch.full_site _ _ _ N.P.read
          (fun k ↦ y l k.1.1 true (k.1.2,k.2)) (N.P.socket i a)
      let m := (N.P.split i a).1
      exact Ch.full_site fair id (S.hidden l ⟨i,m⟩) (fun _ : N.P.Inner ↦ id)
        (fun k ↦ y l i false ((N.P.split i).symm (m,k))) (N.P.split i a).2
    exact le_rfl

def fullMark (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) : Mark :=
  (N.tapped (N.sheet Q x) l i q a,N.posterior BP.normalize
    (S.allow (N.sheet Q x)) K (N.syndrome K (N.sheet Q x))
    (N.pin (N.sheet Q x)) (N.weights Q (N.data Q x)) t l i q a)

end Net.Reveal
end
end Capacity

