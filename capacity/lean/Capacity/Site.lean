module

public import Capacity.Layout
public import Capacity.ProjectionOrder

/-! Joint visible updates and the punctured bit update. -/

@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Ch
theorem focus_id {A : Type} [Fintype A] (p : FD A) (hp : ∀ a,0 < p a) (x : Ch A) :
    focus p id x = x := by
  have he : (fun a ↦ (p.fibre id a).bind x.law) = x.law := by
    funext a
    rw [show p.fibre id a = FD.pure a from FD.fibre_map p id Function.injective_id (hp a),
      FD.pure_bind]
  exact congrArg (fun k : A → FD x.Y ↦ Ch.mk x.Y k) he

theorem residual_swap (x y : BC) :
    (x.pair y).residual fair = (y.pair x).residual fair := by
  rw [residual,residual,info_swap]

theorem residual_pair_mix {I : Type} [Fintype I] (p : FD I) (x : I → BC) (y : BC) :
    ((mix p x).pair y).residual fair = p.E (fun i ↦ ((x i).pair y).residual fair) := by
  have hm (u : BC) : (u.pair y).residual fair = u.residual fair - y.gain fair u := by
    unfold residual gain
    ring
  simp only [hm,residual_mix,gain_mix_prior,FD.sub]

end Ch

namespace Layout
variable {ι : Type} (P : Layout ι)

abbrev punct (q : BC) :=
  Ch.held (Ch.null B₂) (fun _ : P.Inner ↦ id) (fun _ ↦ q)
abbrev arm (q : BC) :=
  Ch.cavity (Ch.null B₂) (fun _ : P.Inner ↦ id) (fun _ ↦ q) fair

def hide (q : BC) := Ch.mix (FD.unif P.Inner) (P.arm q)

theorem punct_Z (q : BC) : (P.punct q).Z = q.Z ^ P.D := by
  unfold punct Ch.held
  rw [Ch.Z_pair,Ch.Z_null,one_mul,Ch.Z_all]
  change (∏ _ : P.Inner, q.Z) = _
  rw [prod_const,card_univ,Fintype.card_fin]

theorem arm_Z (q : BC) (a : P.Inner) : (P.arm q a).Z = q.Z ^ (P.D-1) := by
  unfold arm Ch.cavity
  rw [Ch.focus_id _ (fun b ↦ FD.unif_pos b),Ch.rest,Ch.Z_pair,Ch.Z_null,one_mul,Ch.Z_all]
  change (∏ _ : {j : P.Inner // j ≠ a}, q.Z) = _
  rw [prod_const,card_univ,Fintype.card_subtype_compl]
  simp [Inner]

theorem hide_Z (q : BC) : (P.hide q).Z = q.Z ^ (P.D-1) := by
  rw [hide,Ch.Z_mix]
  simp only [arm_Z,FD.const]

theorem hide_mono : Monotone P.hide := by
  intro q q' h
  exact Ch.mix_mono _ fun a ↦ Ch.cavity_mono (Ch.null B₂)
    (fun _ : P.Inner ↦ id) fair (x:=fun _ ↦ q) (x':=fun _ ↦ q')
    (fun _ ↦ h) a

theorem hide_full (q : BC) :
    ((P.hide q).pair q).residual fair = (P.punct q).residual fair := by
  rw [hide,Ch.residual_pair_mix]
  refine Eq.trans ?_ ((FD.unif P.Inner).const _)
  apply FD.agree
  intro a
  have he := Ch.whole_slot (Ch.null B₂) (fun _ : P.Inner ↦ id) (fun _ ↦ q) fair
    (fun _ ↦ FD.map_id _) a
  rw [Ch.focus_id _ (fun b ↦ FD.unif_pos b)] at he
  exact he.symm

theorem punct_step {q q' : BC} (h : q ≤ q') :
    (P.D:ℝ)*(q'.gain fair (P.hide q')-q.gain fair (P.hide q')) ≤
      (P.punct q').info fair - (P.punct q).info fair := by
  have he := Ch.site_step (Ch.null B₂) (fun _ : P.Inner ↦ id) fair
    (x:=fun _ ↦ q) (y:=fun _ ↦ q') (fun _ ↦ FD.map_id _) (fun _ ↦ h)
  rw [hide,Ch.gain_mix_prior,Ch.gain_mix_prior,← FD.sub,FD.unif_E,Fintype.card_fin,
    mul_div_cancel₀ _ (by have := P.d_ge; unfold D at *; positivity)]
  exact he

variable [Fintype ι] [DecidableEq ι] (Q : Ch P.Visible)
variable (y : Messages ι)

abbrev seen := Ch.held Q P.read (P.feedV y)
abbrev leave := Ch.cavity Q P.read (P.feedV y) P.prior
def field (j : P.Coord) :=
  (Ch.focus P.prior (fun u ↦ u j) (P.seen Q y)).residual fair

def send : Messages ι := fun i b ↦
  if b then Ch.mix (FD.unif (P.Label i)) (fun a ↦ P.leave Q y (P.socket i a))
  else P.hide (y i false)

def h (i : ι) := (P.punct (y i false)).residual fair
def v (i : ι) := (FD.unif (Fin (P.n i))).E (fun j ↦ P.field Q y ⟨i,j⟩)
def G := (P.seen Q y).residual P.prior

omit [Fintype ι] [DecidableEq ι] in
theorem h_range (i : ι) : P.h y i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Ch.residual_nonneg _ _,(Ch.residual_le fair _).trans_eq FD.ent_fair⟩

theorem v_range (i : ι) : P.v Q y i ∈ Set.Icc (0:ℝ) 1 :=
  FD.range _ fun _ ↦ ⟨Ch.residual_nonneg _ _,(Ch.residual_le fair _).trans_eq FD.ent_fair⟩

theorem v_sum (i : ι) :
    (P.n i:ℝ)*P.v Q y i = ∑ j : Fin (P.n i),P.field Q y ⟨i,j⟩ := by
  rw [v,FD.unif_E,Fintype.card_fin,mul_div_cancel₀ _ (by have := P.n_pos i; positivity)]

theorem send_visible (i : ι) :
    P.send Q y i true =
      Ch.mix (FD.unif (P.Label i)) (fun a ↦ P.leave Q y (P.socket i a)) := rfl
theorem send_punct (i : ι) : P.send Q y i false = P.hide (y i false) := rfl

theorem send_mono : Monotone (P.send Q) := by
  intro y y' hy i b
  cases b
  · exact P.hide_mono (hy i false)
  · rw [send_visible,send_visible]
    exact Ch.mix_mono _ fun a ↦ Ch.cavity_mono Q P.read P.prior
      (x:=P.feedV y) (x':=P.feedV y') (fun j ↦ hy j.1.1 true) _

theorem send_full (i : ι) (b : Bool) :
    ((P.send Q y i b).pair (y i b)).residual fair =
      if b then P.v Q y i else P.h y i := by
  cases b
  · exact P.hide_full _
  rw [send_visible,Ch.residual_pair_mix]
  have hi (a : P.Label i) :
      ((P.leave Q y (P.socket i a)).pair (y i true)).residual fair =
        P.field Q y ⟨i,a.1⟩ := by
    exact (Ch.whole_slot Q P.read (P.feedV y) P.prior P.prior_fair (P.socket i a)).symm
  simp_rw [hi]
  have hu : FD.unif (P.Label i) = (FD.unif (Fin (P.n i))).tensor (FD.unif (Fin 16)) :=
    FD.unif_tensor.symm
  rw [hu,FD.tensor_E]
  simp only [FD.const,ite_true]
  rfl

theorem visible_step {x y : Messages ι} (hxy : x ≤ y) :
    (∑ i,16*(P.n i:ℝ)*((y i true).gain fair (P.send Q y i true) -
                       (x i true).gain fair (P.send Q y i true))) ≤
      (P.seen Q y).info P.prior - (P.seen Q x).info P.prior := by
  have he := Ch.site_step Q P.read P.prior (x:=P.feedV x) (y:=P.feedV y)
    P.prior_fair (fun j ↦ hxy j.1.1 true)
  rw [sum_ports] at he
  refine le_trans (le_of_eq ?_) he
  apply Fintype.sum_congr
  intro i
  rw [send_visible,Ch.gain_mix_prior,Ch.gain_mix_prior,← FD.sub,P.uniform_label]
  rfl

end Layout
end
end Capacity

