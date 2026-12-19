module

public import Capacity.Tickets

/-! A directed edge carries a marked bit site-to-row and a function of
the target bit row-to-site. The latter representation eliminates the
parent bit before analyzing independence. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι) (Q : Ch N.P.Visible)

def sent (t : ℕ) (x : N.World Q) : N.Mail ℝ :=
  N.extrinsic N.bare (N.keys Q x) (N.syndrome (N.keys Q x) (N.sheet Q x))
    (N.pin (N.sheet Q x)) (N.weights Q (N.data Q x)) t

def returned (t : ℕ) (x : N.World Q) : N.Mail ℝ :=
  N.toSites (N.keys Q x) (N.checkMsg BP.normalize (N.keys Q x)
    (N.syndrome (N.keys Q x) (N.sheet Q x)) (N.sent Q t x))

def mark (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) : Mark :=
  (N.tapped (N.sheet Q x) l i q a,N.sent Q t x l i q a)

def arrive (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) : Mark :=
  let u := N.reverse (N.keys Q x) i q (l,a)
  N.mark Q t u.1 i q u.2 x

def rowReply (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i)
    (b : B₂) (x : N.World Q) : Weight :=
  let u := fun j : {p : Port // p ≠ (q,a.2)} ↦ N.arrive Q t l i j.val.1 (a.1,j.val.2) x
  BP.row (b+Ch.par (fun j ↦ (u j).1)) fun j ↦ (u j).2

def feedback (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i)
    (b : B₂) (x : N.World Q) : Weight :=
  let u := N.forward (N.keys Q x) i q (l,a)
  N.rowReply Q t u.1 i q u.2 b x

theorem row_actual (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) :
    N.checkMsg BP.normalize (N.keys Q x)
      (N.syndrome (N.keys Q x) (N.sheet Q x)) (N.sent Q t x) l i q a =
    N.rowReply Q t l i q a (N.toChecks (N.keys Q x)
      (N.tapped (N.sheet Q x)) l i q a) x := by
  unfold checkMsg
  rw [N.target _ _ _ _ (q,a.2)]
  rfl

theorem edge_actual (t : ℕ) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) :
    N.returned Q t x l i q a =
    N.feedback Q t l i q a (N.tapped (N.sheet Q x) l i q a) x := by
  let u := N.forward (N.keys Q x) i q (l,a)
  refine (N.row_actual Q t u.1 i q u.2 x).trans ?_
  have he := congrFun (congrFun (congrFun (congrFun
    (N.toSites_checks (N.keys Q x) (N.tapped (N.sheet Q x))) l) i) q) a
  exact congrArg (fun b ↦ N.rowReply Q t u.1 i q u.2 b x) he

theorem sent_succ (t : ℕ) (x : N.World Q) : N.sent Q (t+1) x =
    N.siteMsg BP.normalize N.bare (N.pin (N.sheet Q x)) (N.weights Q (N.data Q x)) (N.returned Q t x) :=
  by rw [sent,extrinsic,decode];rfl

theorem sent_public (t : ℕ) (l : N.Loc) (hl : ¬ N.F.free l.1)
    (i : ι) (q : Bool) (a : N.P.Label i) (x : N.World Q) :
    N.sent Q t x l i q a = BP.fixed (N.tapped (N.sheet Q x) l i q a) := by
  cases t with
  | zero => exact N.start_public _ _ hl _ _ _
  | succ t =>
    rw [sent_succ,siteMsg,ite_eq_right hl]
    exact N.start_public _ _ hl _ _ _

def ideal : ℕ → N.F.Z → (i : ι) → Bool → N.P.Label i → BC
  | 0 => fun z _ _ _ ↦ if N.F.free z then Ch.null B₂ else Ch.full B₂
  | t+1 => fun z i q a ↦ if N.F.free z then
    let y := N.P.toSite Q N.F t z
    if q then N.P.leave Q y (N.P.socket i a)
    else N.P.arm (y i false) (N.P.split i a).2
    else Ch.full B₂

theorem ideal_public (t : ℕ) (z : N.F.Z) (hz : ¬N.F.free z)
    (i : ι) (q : Bool) (a : N.P.Label i) : N.ideal Q t z i q a = Ch.full B₂ := by
  cases t <;> simp [ideal,hz]

theorem marked_mean (t : ℕ) (z : N.F.Z) (i : ι) (q : Bool) (f : Mark → ℝ) :
    (FD.unif (N.P.Label i)).E (fun a ↦ (N.ideal Q t z i q a).marked f) =
    (N.P.ring Q N.F t z i q).marked f := by
  by_cases hz : N.F.free z
  · cases t with
    | zero =>
      simp only [ideal,Layout.ring,hz,ite_true,FD.const]
      rfl
    | succ t =>
      rw [N.P.ring_succ _ _ _ _ hz]
      cases q
      · simp only [ideal,hz,ite_true,Bool.false_eq_true,ite_false,Layout.send_punct,Layout.hide,
          Ch.marked_mix]
        let u := fun a ↦ (N.P.arm (N.P.toSite Q N.F t z i false) a).marked f
        have he := congrArg (fun r ↦ r.E (fun y ↦ u y.2)) (FD.unif_map_equiv (N.P.split i))
        rw [FD.map_E,← FD.unif_tensor (A:=Fin (N.P.k i)) (B:=N.P.Inner),FD.tensor_E] at he
        simp only [FD.const] at he
        exact he
      simp only [ideal,hz,ite_true,Layout.send_visible,Ch.marked_mix]
  rw [N.P.ring_public _ _ _ _ hz]
  simp only [ideal_public _ _ _ _ hz,FD.const]
  rfl

def checkIdeal (t : ℕ) (z : N.F.Z) (i : ι) (q : Bool) (a : N.P.Label i) :=
  Ch.reply (Row.incoming (N.P.toRow Q N.F t z i)) (q,a.2)

theorem observe_mean (t : ℕ) (z : N.F.Z) (i : ι) (q : Bool) (b : B₂) (f : Weight → ℝ) :
    (FD.unif (N.P.Label i)).E (fun a ↦ (N.checkIdeal Q t z i q a).observe b f) =
    (Layout.receive (N.P.toRow Q N.F t z) i q).observe b f := by
  rw [← FD.unif_tensor,FD.tensor_E,Layout.receive,Row.out,Ch.observe_mix]
  simp only [checkIdeal,FD.const]

end Net
end
end Capacity

