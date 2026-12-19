module

public import Capacity.Iteration

/-! The two-sender example. Without a boundary every individual message
is uninformative, even when every nonempty cut has strictly positive slack. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Example

def P : Layout Bool := ⟨3,by decide,fun _ ↦ 1,fun _ ↦ by decide⟩
abbrev Triple := Fin 3 → B₂

def combine (u : P.Visible) : Triple := fun k ↦ u ⟨false,k⟩ + u ⟨true,k⟩

def addend (i : Bool) (x : Triple) : P.Visible := fun j ↦
  if j.1 = i then x j.2 else 0

theorem shift (i : Bool) (x : Triple) (u : P.Visible) :
    combine (u + addend i x) = combine u + x := by
  funext k
  cases i <;> simp [combine,addend,add_assoc,add_comm,add_left_comm]

theorem uniform {A : Type} [Fintype A] (s : P.Visible → A) (i : Bool)
    (hs : ∀ u x,s (u + addend i x) = s u) (b : A) (hb : 0 < P.prior.map s b) :
    (P.prior.fibre s b).map combine = FD.unif Triple := by
  let p := P.prior.fibre s b
  have he (x : Triple) : p.map (Equiv.addRight (addend i x)) = p := by
    ext v
    obtain ⟨u,rfl⟩ := (Equiv.addRight (addend i x)).surjective v
    rw [FD.map_apply_inj _ _ (Equiv.addRight _).injective]
    apply mul_left_cancel₀ hb.ne'
    change P.prior.map s b * P.prior.fibre s b u =
      P.prior.map s b * P.prior.fibre s b (u + addend i x)
    unfold FD.fibre FD.map
    rw [FD.bayes,FD.bayes,hs]
    rw [show P.prior = FD.unif P.Visible from FD.unif_pi (A:=fun _ : P.Coord ↦ B₂)]
    rfl
  apply FD.ext_E
  intro f
  change (p.map combine).E f = _
  rw [FD.map_E]
  have hx (x : Triple) : p.E (fun u ↦ f (combine u)) = p.E (fun u ↦ f (combine u + x)) := by
    conv_lhs => rw [← he x,FD.map_E]
    exact FD.agree p fun u ↦ congrArg f (shift i x u)
  have hy (u : P.Visible) : (FD.unif Triple).E (fun x ↦ f (combine u+x)) =
      (FD.unif Triple).E f :=
    (FD.map_E _ (Equiv.addLeft (combine u)) f).symm.trans
      (congrArg (fun r ↦ r.E f) (FD.unif_map_equiv (Equiv.addLeft (combine u))))
  rw [← FD.const (FD.unif Triple) (p.E _)]
  refine (FD.agree _ hx).trans ?_
  rw [FD.swap]
  exact (FD.agree p hy).trans (p.const _)

variable (W : Ch Triple)
def Q := Ch.pull combine W

theorem cuts (S : Finset Bool) (hS : S ≠ ∅) :
    P.I (Q W) S = W.info (FD.unif Triple) := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hS
  have hs (u : P.Visible) (x : Triple) : P.other S (u + addend i x) = P.other S u := by
    funext j
    have hn : j.val.1 ≠ i := fun e ↦ j.property (e.symm ▸ hi)
    simp [Layout.other,addend,hn]
  rw [Layout.I,Ch.gain_post]
  refine Eq.trans ?_ ((P.prior.map (P.other S)).const _)
  apply FD.agree_pos
  intro v hv
  refine (FD.pay_map (P.prior.fibre (P.other S) v) combine W.law).trans ?_
  exact congrArg (fun r : FD Triple ↦ r.pay W.law) (uniform (P.other S) i hs v hv)

theorem slack (S : Finset Bool) (hS : S ≠ ∅) :
    P.slack (Q W) S = W.info (FD.unif Triple) - S.card := by
  rw [Layout.slack,cuts W S hS]
  simp [P]

theorem relative_cost (S : Finset Bool) (hS : S ≠ ∅) :
    P.Ψ (Q W) (P.point (Q W) S) - P.H₀ = W.info (FD.unif Triple) - S.card := by
  rw [P.point_cost,slack W S hS,add_sub_cancel_left]

theorem margin : P.Meets (Q W) (W.info (FD.unif Triple) - 2) := by
  intro S hS
  rw [slack W S hS]
  have hc : S.card ≤ 2 := (card_le_univ _).trans_eq Fintype.card_bool
  exact sub_le_sub_left (by exact_mod_cast hc) _

theorem noiseless : (Ch.full Triple).info (FD.unif Triple) = 3 := by
  rw [Ch.info_full,← FD.unif_pi (A:=fun _ : Fin 3 ↦ B₂),FD.ent_pi]
  simp [FD.ent_fair]

theorem invisible (j : P.VPort) : Ch.focus P.prior (P.read j) (Q W) ≤ Ch.null B₂ := by
  have hs (u : P.Visible) (x : Triple) : P.read j (u + addend (!j.1.1) x) = P.read j u := by
    have hn : j.1.1 ≠ !j.1.1 := by cases j.1.1 <;> decide
    simp [Layout.read,addend,hn]
  refine ⟨fun _ ↦ (FD.unif Triple).bind W.law,fun b ↦ ?_⟩
  have hb : 0 < (P.prior.map (P.read j)) b := by rw [P.prior_fair];exact FD.unif_pos b
  apply FD.ext_E
  intro f
  change W.Y → ℝ at f
  change ((P.prior.fibre (P.read j) b).bind (fun a ↦ W.law (combine a))).E f =
    ((FD.pure ()).bind (fun _ ↦ (FD.unif Triple).bind W.law)).E f
  rw [FD.pure_bind,← uniform (P.read j) (!j.1.1) hs b hb,FD.bind_E,FD.bind_E,FD.map_E]

open Layout

theorem masked : P.send (Q W) (mask univ) ≤ Hbot Bool := by
  have hh : P.seen (Q W) (mask univ) ≤ Q W := by
    unfold seen Ch.held
    rw [P.mask_observation]
    apply Ch.proj (fun y ↦ (y,fun _ ↦ 0))
    intro a f
    rw [Ch.pair_E]
    exact FD.agree _ fun y ↦ by
      change (FD.pure (P.revealed univ a)).E (fun v ↦ f (y,v)) = _
      rw [FD.pure_E,show P.revealed univ a = (fun _ ↦ 0) by funext k;simp [revealed]]
      rfl
  intro i b
  cases b
  · exact Ch.blind _ (P.mask_punct _ _ (mem_univ i))
  rw [send_visible]
  apply Ch.blind
  rw [Ch.Z_mix]
  refine le_trans (FD.const _ 1).symm.le (FD.mono _ ?_)
  intro a
  let j := P.socket i a
  have he : Ch.rest (Q W) P.read (P.feedV (mask univ)) j ≤ Q W :=
    ((Ch.left _ _).trans (Ch.split_forward _ _ _ _)).trans hh
  exact Ch.Z_null.symm.trans_le (Ch.Z_anti ((Ch.focus_mono P.prior (P.read j) he).trans
    (invisible W j)))

theorem stalled (n : ℕ) : P.iterate (Q W) n ≤ Hbot Bool := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have ha := receive_mono (ih.trans (bot_le (P.send (Q W) (mask univ))))
    exact (P.send_mono (Q W) (ha.trans (P.mask_fixed _ _).2)).trans (masked W)

theorem stalled_replies (n : ℕ) :
    receive (P.iterate (Q W) n) ≤ Hbot Bool := by
  have ha := receive_mono ((stalled W n).trans (bot_le (P.send (Q W) (mask univ))))
  exact (ha.trans (P.mask_fixed _ _).2).trans (fun i b ↦ mask_blind _ (mem_univ i) b)

end Example
end
end Capacity

