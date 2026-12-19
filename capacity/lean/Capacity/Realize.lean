module

public import Capacity.Route

/-! Exact finite-depth density evolution. -/
@[expose] public section
namespace Capacity
noncomputable section

theorem Sim.same {G Ω U : Type} [Fintype G] [DecidableEq G] [Fintype Ω]
    {p : FD Ω} {s : Set G} {a b : (G → Ω) → U} {law : (U → ℝ) → ℝ}
    (h : Sim p s a law) (he : ∀ x, b x = a x) : Sim p s b law :=
  (funext he).symm ▸ h

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι) (Q : Ch N.P.Visible)
  {t r : ℕ}

theorem visible_sim (hr : r ≤ N.depth) (hs : N.ReturnOK Q t r)
    (l : N.Loc) (hl : N.F.free l.1) (i : ι) (a : N.P.Label i) :
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.start i true a))
      (N.mark Q (t+1) l i true a) (N.ideal Q (t+1) l.1 i true a).marked := by
  let j := N.P.socket i a
  let I := {k : N.P.VPort // k ≠ j}
  let d := fun k : I ↦ N.P.vent k
  have hd : Function.Injective d := fun _ _ he ↦ Subtype.ext (N.P.vent_inj he)
  have hc : ∀ k,N.P.start i true a ≠ d k :=
    fun k he ↦ k.property (N.P.vent_inj he.symm)
  have hu : N.P.prior = FD.unif N.P.Visible := FD.unif_pi (A:=fun _ : N.P.Coord ↦ B₂)
  have H := N.H.site_sim (g:=l.2) (N.ticket Q) hr d hd hc
    Q (N.P.read j) (fun k ↦ N.P.read k) (fun k ↦ N.P.toSite Q N.F t l.1 k.val.1.1 true)
    N.P.prior hu (N.P.prior_fair j) (N.localV Q l.1) (N.localV_read Q l.1)
    (fun k ↦ N.feedback Q t l k.val.1.1 true (k.val.1.2,k.val.2))
    (fun k b ↦ hs l k.val.1.1 true (k.val.1.2,k.val.2) b)
  rw [ideal]
  simp only [hl,ite_true]
  refine H.same ?_
  intro x
  unfold mark
  rw [sent_succ,siteMsg,ite_eq_left hl,ite_eq_left rfl]
  apply Prod.ext
  · rfl
  change BP.site (N.P.read j) (fun k : I ↦ N.P.read k) (N.weights Q (N.data Q x) l)
    (fun k ↦ N.returned Q t x l k.val.1.1 true (k.val.1.2,k.val.2)) = _
  simp only [edge_actual]
  rfl

theorem hidden_sim (hr : r ≤ N.depth) (hs : N.ReturnOK Q t r)
    (l : N.Loc) (hl : N.F.free l.1) (i : ι) (a : N.P.Label i) :
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.start i false a))
      (N.mark Q (t+1) l i false a) (N.ideal Q (t+1) l.1 i false a).marked := by
  let m := (N.P.split i a).1
  let j := (N.P.split i a).2
  let I := {k : N.P.Inner // k ≠ j}
  let d := fun k : I ↦ N.P.hidden i m k
  have hd : Function.Injective d := fun _ _ he ↦ Subtype.ext (N.P.hidden_inj i m he)
  have hc : ∀ k,N.P.start i false a ≠ d k := by
    intro k hk
    have he : a = (N.P.split i).symm (m,k.val) := N.P.start_inj i false hk
    have he' := congrArg (N.P.split i) he
    rw [Equiv.apply_symm_apply] at he'
    exact k.property (congrArg Prod.snd he'.symm)
  have H := N.H.site_sim (g:=l.2) (N.ticket Q) hr d hd hc
    (Ch.null B₂) id (fun _ ↦ id) (fun _ ↦ N.P.toSite Q N.F t l.1 i false)
    fair rfl (FD.map_id fair) (N.localP Q l.1 ⟨i,m⟩) (N.localP_read Q l.1 ⟨i,m⟩)
    (fun k ↦ N.feedback Q t l i false ((N.P.split i).symm (m,k.val)))
    (fun k b ↦ hs l i false ((N.P.split i).symm (m,k.val)) b)
  rw [ideal]
  simp only [hl,ite_true,Bool.false_eq_true,ite_false]
  refine H.same ?_
  intro x
  unfold mark
  rw [sent_succ,siteMsg,ite_eq_left hl,ite_eq_right Bool.false_ne_true]
  apply Prod.ext
  · rfl
  change BP.site id (fun _ : I ↦ id) (fun _ ↦ 1)
    (fun k ↦ N.returned Q t x l i false ((N.P.split i).symm (m,k.val))) =
    BP.site id _ (fun _ ↦ FD.pure () ()) _
  have hb (k : I) : N.tapped (N.sheet Q x) l i false ((N.P.split i).symm (m,k.val)) =
      (N.sheet Q x l).2 ⟨i,m⟩ := by simp [tapped,Layout.bit]
  simp only [edge_actual,hb,FD.pure_apply,ite_true]
  rfl

theorem boundary_sim (t r : ℕ) (l : N.Loc) (hl : ¬ N.F.free l.1)
    (i : ι) (q : Bool) (a : N.P.Label i) :
    Sim (N.ticket Q) (N.H.sector r l.2 (N.P.start i q a))
      (N.mark Q t l i q a) (N.ideal Q t l.1 i q a).marked := by
  rw [ideal_public _ _ _ _ hl]
  let w := fun v : N.Ticket Q ↦ N.P.bit (v.2 l.1).1 i q a
  have H := Sim.sample (N.ticket Q) l.2 (fun v ↦ (w v,BP.fixed (w v)))
    (s:=N.H.sector r l.2 (N.P.start i q a)) (Or.inl rfl)
    (law:=(Ch.full B₂).marked) (fun f ↦
      (N.bit_read Q l.1 i q a (fun b ↦ f (b,BP.fixed b))).trans (Ch.marked_full f).symm)
  exact H.same fun x ↦ Prod.ext rfl (N.sent_public Q t l hl i q a x)

theorem initial_sim (r : ℕ) : N.SiteOK Q 0 r := by
  intro l i q a
  by_cases hl : N.F.free l.1
  · rw [ideal]
    simp only [hl,ite_true]
    let w := fun v : N.Ticket Q ↦ N.P.bit (v.2 l.1).1 i q a
    have H := Sim.sample (N.ticket Q) l.2 (fun v ↦ (w v,BP.quiet))
      (s:=N.H.sector r l.2 (N.P.start i q a)) (Or.inl rfl)
      (law:=(Ch.null B₂).marked) (fun f ↦
        (N.bit_read Q l.1 i q a (fun b ↦ f (b,BP.quiet))).trans (Ch.marked_null f).symm)
    exact H.same fun x ↦ Prod.ext rfl (N.start_cold (N.sheet Q x) l hl i q a)
  exact N.boundary_sim Q 0 r l hl i q a

theorem exact_tree (t : ℕ) (ht : 4*t ≤ N.depth) : N.SiteOK Q t (4*t) := by
  induction t with
  | zero => exact N.initial_sim Q _
  | succ t ih =>
    have h := N.feedback_sim Q (by omega : 4*t+2+1 ≤ N.depth)
      (N.check_sim Q (by omega) (ih (by omega)))
    intro l i q a
    by_cases hl : N.F.free l.1
    · rw [show 4*(t+1) = 4*t+2+2 by omega]
      cases q
      · exact N.hidden_sim Q (by omega) h l hl i a
      exact N.visible_sim Q (by omega) h l hl i a
    exact N.boundary_sim Q _ _ _ hl i q a

end Net
end
end Capacity

