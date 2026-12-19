module

public import Capacity.Reveals

/-! Conditional tree law. At fixed keys, a crossing uses a
deterministic branch. The unused random keys in the product space
are ignored in this calculation. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net.Reveal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Net ι}
    (S : N.Reveal) (K : N.Keys) (Q : Ch N.P.Visible)

def sent (t : ℕ) (x : N.World Q) : N.Mail ℝ :=
  N.extrinsic (S.allow (N.sheet Q x)) K (N.syndrome K (N.sheet Q x))
    (N.pin (N.sheet Q x)) (N.weights Q (N.data Q x)) t

def returned (t : ℕ) (x : N.World Q) : N.Mail ℝ :=
  N.toSites K (N.checkMsg BP.normalize K
    (N.syndrome K (N.sheet Q x)) (S.sent K Q t x))

def mark (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) : Mark :=
  (N.tapped (N.sheet Q x) l i q a,S.sent K Q t x l i q a)

def arrive (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) : Mark :=
  let u := N.reverse K i q (l,a)
  S.mark K Q t u.1 i q u.2 x

def rowReply (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i)
    (b : B₂) (x : N.World Q) : Weight :=
  let u := fun j : {p : Port // p ≠ (q,a.2)} ↦ S.arrive K Q t l i j.val.1 (a.1,j.val.2) x
  BP.row (b+Ch.par (fun j ↦ (u j).1)) fun j ↦ (u j).2

def feedback (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i)
    (b : B₂) (x : N.World Q) : Weight :=
  let u := N.forward K i q (l,a)
  S.rowReply K Q t u.1 i q u.2 b x

theorem row_actual (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) :
    N.checkMsg BP.normalize K
      (N.syndrome K (N.sheet Q x)) (S.sent K Q t x) l i q a =
    S.rowReply K Q t l i q a (N.toChecks K
      (N.tapped (N.sheet Q x)) l i q a) x := by
  unfold checkMsg
  rw [N.target _ _ _ _ (q,a.2)]
  rfl

theorem edge_actual (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) :
    S.returned K Q t x l i q a =
    S.feedback K Q t l i q a (N.tapped (N.sheet Q x) l i q a) x := by
  let u := N.forward K i q (l,a)
  refine (S.row_actual K Q t u.1 i q u.2 x).trans ?_
  have he := congrFun (congrFun (congrFun (congrFun
    (N.toSites_checks K (N.tapped (N.sheet Q x))) l) i) q) a
  exact congrArg (fun b ↦ S.rowReply K Q t u.1 i q u.2 b x) he

theorem sent_succ (t : ℕ) (x : N.World Q) : S.sent K Q (t+1) x =
    N.siteMsg BP.normalize (S.allow (N.sheet Q x)) (N.pin (N.sheet Q x)) (N.weights Q (N.data Q x)) (S.returned K Q t x) :=
  by rw [sent,extrinsic,decode];rfl

theorem sent_public (t : ℕ) (l : N.Loc) (hl : ¬ N.F.free l.1)
    (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) :
    S.sent K Q t x l i q a = BP.fixed (N.tapped (N.sheet Q x) l i q a) := by
  cases t with
  | zero => exact N.start_public _ _ hl _ _ _
  | succ t =>
    rw [sent_succ,siteMsg,ite_eq_right hl]
    exact N.start_public _ _ hl _ _ _

def SiteOK (t r : ℕ) : Prop :=
  ∀ (l : N.Loc) i q a,
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.start i q a))
      (S.mark K Q t l i q a) (S.tree K Q t l i q a).marked

def CheckOK (t r : ℕ) : Prop :=
  ∀ (l : N.Loc) i q a b,
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.finish i q a))
      (S.rowReply K Q t l i q a b) ((rows K (S.tree K Q t) l i q a).observe b)

def ReturnOK (t r : ℕ) : Prop :=
  ∀ (l : N.Loc) i q a b,
    Sim (N.ticket Q) (N.H.branch r l.2 (N.P.start i q a))
      (S.feedback K Q t l i q a b) ((answers K (S.tree K Q t) l i q a).observe b)

variable {t r : ℕ}

theorem arrive_sim (hs : S.SiteOK K Q t r)
    (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) :
    Sim (N.ticket Q) (N.H.branch (r+2) l.2 (N.P.finish i q a))
      (S.arrive K Q t l i q a) (incoming K (S.tree K Q t) l i q a).marked := by
  let c := N.P.finish i q a
  let g := N.H.go c l.2
  let u := N.prev i q l.1 g a (K g)
  exact (hs u.1 i q u.2).more ((N.H.extend r g (N.P.start i q u.2)).trans
    (N.H.inside _ _ _ _ (Ne.symm (N.P.cross i q _ _))))

theorem check_sim (hr : r+2 ≤ N.depth) (hs : S.SiteOK K Q t r) :
    S.CheckOK K Q t (r+2) := by
  intro l i q a b
  let p : Port := (q,a.2)
  let d := fun j : {u : Port // u ≠ p} ↦ N.P.atRow i a.1 j
  have hd : Function.Injective d := fun _ _ he ↦
    Subtype.ext (N.P.atRow_inj i a.1 he)
  have hc : ∀ j,N.P.finish i q a ≠ d j :=
    fun j he ↦ j.property (N.P.atRow_inj i a.1 he.symm)
  exact N.H.check_sim (N.ticket Q) hr d hd hc
    (fun j ↦ incoming K (S.tree K Q t) l i j.val.1 (a.1,j.val.2))
    (fun j ↦ S.arrive K Q t l i j.val.1 (a.1,j.val.2))
    (fun j ↦ S.arrive_sim K Q hs l i j.val.1 (a.1,j.val.2)) b

theorem feedback_sim (hs : S.CheckOK K Q t r) :
    S.ReturnOK K Q t (r+2) := by
  intro l i q a b
  let c := N.P.start i q a
  let g := N.H.go c l.2
  let u := N.next i q l.1 g a (K g)
  exact (hs u.1 i q u.2 b).more ((N.H.extend r g (N.P.finish i q u.2)).trans
    (N.H.inside _ _ _ _ (N.P.cross i q _ _)))

end Net.Reveal
end
end Capacity

