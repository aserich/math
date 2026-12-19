module

public import Capacity.Posterior

/-! Simulating the final belief, with every branch present at the site. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net.Reveal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Net ι}
    (S : N.Reveal) (K : N.Keys) (Q : Ch N.P.Visible)

variable {t r : ℕ}

theorem fullVisible_sim (hr : r ≤ N.depth) (hs : S.ReturnOK K Q t r)
    (l : N.Loc) (hl : N.F.free l.1) (i : ι) (a : N.P.Label i) :
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.finish i true a))
      (S.fullMark K Q (t+1) l i true a) (S.completeTree K Q (t+1) l i true a).marked := by
  let j := N.P.socket i a
  let I := N.P.VPort
  let d := fun k : I ↦ N.P.vent k
  have hd : Function.Injective d := N.P.vent_inj
  have hc : ∀ k,N.P.finish i true a ≠ d k :=
    fun _ he ↦ Bool.false_ne_true (congrArg Prod.fst he.symm)
  have hu : N.P.prior = FD.unif N.P.Visible := FD.unif_pi (A:=fun _ : N.P.Coord ↦ B₂)
  have H := N.H.site_sim (g:=l.2) (N.ticket Q) hr d hd hc
    (S.visible Q l) (N.P.read j) (fun k ↦ N.P.read k) (fun k ↦ answers K (S.tree K Q t) l k.1.1 true (k.1.2,k.2))
    N.P.prior hu (N.P.prior_fair j) (S.addV Q l) (S.readV Q l)
    (fun k ↦ S.feedback K Q t l k.1.1 true (k.1.2,k.2))
    (fun k b ↦ hs l k.1.1 true (k.1.2,k.2) b)
  rw [completeTree]
  simp only [hl,ite_true]
  refine H.same ?_
  intro x
  unfold fullMark
  rw [posterior,finalSite,ite_eq_left hl,ite_eq_left rfl]
  apply Prod.ext
  · rfl
  change BP.site (N.P.read j) (fun k : I ↦ N.P.read k) (N.screen (S.allow (N.sheet Q x)) (N.weights Q (N.data Q x)) l)
    (fun k ↦ S.returned K Q t x l k.1.1 true (k.1.2,k.2)) = _
  rw [weightV]
  simp only [edge_actual]
  rfl

theorem fullHidden_sim (hr : r ≤ N.depth) (hs : S.ReturnOK K Q t r)
    (l : N.Loc) (hl : N.F.free l.1) (i : ι) (a : N.P.Label i) :
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.finish i false a))
      (S.fullMark K Q (t+1) l i false a) (S.completeTree K Q (t+1) l i false a).marked := by
  let m := (N.P.split i a).1
  let I := N.P.Inner
  let d := fun k : I ↦ N.P.hidden i m k
  have hd : Function.Injective d := N.P.hidden_inj i m
  have hc : ∀ k,N.P.finish i false a ≠ d k :=
    fun _ he ↦ Bool.false_ne_true (congrArg Prod.fst he.symm)
  have H := N.H.site_sim (g:=l.2) (N.ticket Q) hr d hd hc
    (S.hidden l ⟨i,m⟩) id (fun _ ↦ id)
    (fun k ↦ answers K (S.tree K Q t) l i false ((N.P.split i).symm (m,k)))
    fair rfl (FD.map_id fair) (S.addP Q l ⟨i,m⟩) (S.readP Q l ⟨i,m⟩)
    (fun k ↦ S.feedback K Q t l i false ((N.P.split i).symm (m,k)))
    (fun k b ↦ hs l i false ((N.P.split i).symm (m,k)) b)
  rw [completeTree]
  simp only [hl,ite_true,Bool.false_eq_true,ite_false]
  refine H.same ?_
  intro x
  unfold fullMark
  rw [posterior,finalSite,ite_eq_left hl,ite_eq_right Bool.false_ne_true]
  apply Prod.ext
  · rfl
  change BP.site id (fun _ : I ↦ id) (N.hiddenWeight (S.allow (N.sheet Q x)) l ⟨i,m⟩)
    (fun k ↦ S.returned K Q t x l i false ((N.P.split i).symm (m,k))) = _
  have hb (k : I) : N.tapped (N.sheet Q x) l i false ((N.P.split i).symm (m,k)) =
      (N.sheet Q x l).2 ⟨i,m⟩ := by simp [tapped,Layout.bit]
  rw [weightP]
  simp only [edge_actual,hb]
  rfl

theorem posterior_law (t : ℕ) (ht : 4*t ≤ N.depth) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) :
    (N.space Q).E (fun x ↦ BP.loss (S.fullMark K Q t l i q a x)) =
      (S.completeTree K Q t l i q a).mistake := by
  refine Eq.trans ?_ (Ch.marked_loss _)
  cases t with
  | zero => exact (S.exact_tree K Q 0 ht l i q a).eq BP.loss
  | succ t =>
    have h := S.feedback_sim K Q
      (S.check_sim K Q (by omega) (S.exact_tree K Q t (by omega)))
    by_cases hl : N.F.free l.1
    · cases q
      · exact (S.fullHidden_sim K Q (by omega) h l hl i a).eq BP.loss
      exact (S.fullVisible_sim K Q (by omega) h l hl i a).eq BP.loss
    have H := (S.exact_tree K Q (t+1) ht l i q a).eq BP.loss
    have he : S.fullMark K Q (t+1) l i q a = S.mark K Q (t+1) l i q a := by
      funext x
      simp only [fullMark,mark,sent,extrinsic,posterior,decode,finalSite,siteMsg,hl,ite_false]
    rw [he]
    simpa only [completeTree,tree,hl,ite_false] using H

end Net.Reveal
end
end Capacity

