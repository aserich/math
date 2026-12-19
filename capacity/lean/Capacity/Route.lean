module

public import Capacity.Tree

/-! Each transit through a middle vertex realizes a mixture of the
neighboring experiments. Every edge traverses two colors. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι) (Q : Ch N.P.Visible)

def SiteOK (t r : ℕ) : Prop :=
  ∀ (l : N.Loc) i q a,
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.start i q a))
      (N.mark Q t l i q a) (N.ideal Q t l.1 i q a).marked

def CheckOK (t r : ℕ) : Prop :=
  ∀ (l : N.Loc) i q a b,
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.finish i q a))
      (N.rowReply Q t l i q a b) ((N.checkIdeal Q t l.1 i q a).observe b)

def ReturnOK (t r : ℕ) : Prop :=
  ∀ (l : N.Loc) i q a b,
    Sim (N.ticket Q) (N.H.branch r l.2 (N.P.start i q a))
      (N.feedback Q t l i q a b) ((N.P.toSite Q N.F t l.1 i q).observe b)

variable {t r : ℕ}

theorem arrive_sim (hr : r+1 ≤ N.depth) (hs : N.SiteOK Q t r)
    (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) :
    Sim (N.ticket Q) (N.H.branch (r+2) l.2 (N.P.finish i q a))
      (N.arrive Q t l i q a) (N.P.toRow Q N.F t l.1 i q).marked := by
  let c := N.P.finish i q a
  let g := N.H.go c l.2
  let u := fun v : N.Ticket Q ↦ N.prev i q l.1 g a v.1
  refine N.H.select (N.ticket Q) (g:=l.2) (c:=c) hr (fun v ↦ N.P.start i q (u v).2)
    (fun _ ↦ Ne.symm (N.P.cross i q _ _)) (fun v ↦ N.mark Q t (u v).1 i q (u v).2)
    (fun v ↦ (N.ideal Q t (u v).1.1 i q (u v).2).marked) ?_ ?_
  · intro v
    exact (hs _ _ _ _).more (N.H.extend r g (N.P.start i q (u v).2))
  intro f
  refine (N.key_read Q i a (fun j a' ↦ (N.ideal Q t (N.F.source l.1 j) i q a').marked f)).trans ?_
  unfold Layout.toRow Layout.ringBack Layout.average
  rw [Ch.marked_mix]
  exact FD.agree _ fun j ↦ N.marked_mean Q _ _ _ _ f

theorem check_sim (hr : r+2 ≤ N.depth) (hs : N.SiteOK Q t r) :
    N.CheckOK Q t (r+2) := by
  intro l i q a b
  let p : Port := (q,a.2)
  let d := fun j : {u : Port // u ≠ p} ↦ N.P.atRow i a.1 j
  have hd : Function.Injective d := fun _ _ he ↦
    Subtype.ext (N.P.atRow_inj i a.1 he)
  have hc : ∀ j,N.P.finish i q a ≠ d j :=
    fun j he ↦ j.property (N.P.atRow_inj i a.1 he.symm)
  exact N.H.check_sim (N.ticket Q) hr d hd hc
    (fun j ↦ N.P.toRow Q N.F t l.1 i j.val.1)
    (fun j ↦ N.arrive Q t l i j.val.1 (a.1,j.val.2))
    (fun j ↦ N.arrive_sim Q (by omega) hs l i j.val.1 (a.1,j.val.2)) b

theorem feedback_sim (hr : r+1 ≤ N.depth) (hs : N.CheckOK Q t r) :
    N.ReturnOK Q t (r+2) := by
  intro l i q a b
  let c := N.P.start i q a
  let g := N.H.go c l.2
  let u := fun v : N.Ticket Q ↦ N.next i q l.1 g a v.1
  refine N.H.select (N.ticket Q) (g:=l.2) (c:=c) hr (fun v ↦ N.P.finish i q (u v).2)
    (fun _ ↦ N.P.cross i q _ _) (fun v ↦ N.rowReply Q t (u v).1 i q (u v).2 b)
    (fun v ↦ (N.checkIdeal Q t (u v).1.1 i q (u v).2).observe b) ?_ ?_
  · intro v
    exact (hs _ _ _ _ _).more (N.H.extend r g (N.P.finish i q (u v).2))
  intro f
  refine (N.key_read Q i a (fun j a' ↦
    (N.checkIdeal Q t (N.F.center l.1 j) i q a').observe b f)).trans ?_
  unfold Layout.toSite Layout.ringForth Layout.average
  rw [Ch.observe_mix]
  exact FD.agree _ fun j ↦ N.observe_mean Q _ _ _ _ b f

end Net
end
end Capacity

