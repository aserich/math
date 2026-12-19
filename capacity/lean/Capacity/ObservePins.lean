module

public import Capacity.Keyed

/-! Local likelihoods vanish at exactly the candidates excluded by
the extra side observation, in addition to the original channel zeros. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net.Reveal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Net ι}
    (S : N.Reveal) (K : N.Keys) (Q : Ch N.P.Visible)

def addV (l : N.Loc) (v : N.Ticket Q) : N.P.Visible × (S.visible Q l).Y :=
  let w := N.localV Q l.1 v
  (w.1,w.2,S.vis l w.1)

def addP (l : N.Loc) (j : N.P.Punct) (v : N.Ticket Q) : B₂ × (S.hidden l j).Y :=
  let b := (N.localP Q l.1 j v).1
  (b,S.hid l j b)

theorem readV (l : N.Loc) (f : N.P.Visible × (S.visible Q l).Y → ℝ) :
    (N.ticket Q).E (fun v ↦ f (S.addV Q l v)) = (N.P.prior.join (S.visible Q l).law).E f := by
  refine (N.localV_read Q l.1 (fun w ↦ f (w.1,w.2,S.vis l w.1))).trans ?_
  rw [FD.join_E,FD.join_E]
  apply FD.agree
  intro u
  refine Eq.trans ?_ (Ch.pair_E Q (Ch.see (S.vis l)) u (fun o ↦ f (u,o))).symm
  apply FD.agree
  intro y
  exact (FD.pure_E (S.vis l u) (fun v ↦ f (u,y,v))).symm

theorem readP (l : N.Loc) (j : N.P.Punct) (f : B₂ × (S.hidden l j).Y → ℝ) :
    (N.ticket Q).E (fun v ↦ f (S.addP Q l j v)) = (fair.join (S.hidden l j).law).E f := by
  refine (N.localP_read Q l.1 j (fun w ↦ f (w.1,S.hid l j w.1))).trans ?_
  refine Eq.trans (FD.join_E fair (Ch.null B₂).law (fun w ↦ f (w.1,S.hid l j w.1))) ?_
  rw [FD.join_E]
  apply FD.agree
  intro b
  refine Eq.trans (FD.const ((Ch.null B₂).law b) (f (b,S.hid l j b))) ?_
  exact (FD.pure_E (S.hid l j b) (fun v ↦ f (b,v))).symm

theorem weightV (l : N.Loc) (x : N.World Q) :
    N.screen (S.allow (N.sheet Q x)) (N.weights Q (N.data Q x)) l =
      fun u ↦ (S.visible Q l).law u (S.addV Q l (x l.2)).2 := by
  funext u
  change _ = ((Q.law u).tensor (FD.pure (S.vis l u)))
    (N.data Q x l,S.vis l (N.sheet Q x l).1)
  simp [screen,allow,weights,FD.tensor_apply,mul_ite]

omit [Fintype ι] [DecidableEq ι] in
theorem weightP (l : N.Loc) (j : N.P.Punct) (x : N.World Q) :
    N.hiddenWeight (R:=ℝ) (S.allow (N.sheet Q x)) l j =
      fun b ↦ (S.hidden l j).law b (S.addP Q l j (x l.2)).2 := by
  funext b
  change _ = FD.pure (S.hid l j b) (S.hid l j ((N.sheet Q x l).2 j))
  simp [hiddenWeight,allow]

end Net.Reveal
end
end Capacity

