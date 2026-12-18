module
public import Bethe.Clipped
public import Bethe.PaperFinite

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical
variable {G : Graph} {d R : ℕ} {η δ : ℝ}

/- The finite reveal argument with tangent entropy in place of additive smoothing.
   The separator, conditional laws, tilt and component residual are unchanged. -/
def Model.clip_charge (M : Model G) (R : ℕ) (δ : ℝ) (i : G.V) (F H : Finset G.E) :=
  if G.Bad (2*R+6) i then h (M.plusMean i F H) else Clip.loss δ (M.plusMean i F H)

def Model.clip_reserve (M : Model G) (d R : ℕ) (δ : ℝ) (F H : Finset G.E) :=
  d * ∑ i, M.clip_charge R δ i F H

namespace Model
variable (M : Model G)

theorem clip_reserve_bounds (d R : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1) (F H : Finset G.E) :
    M.clip_reserve d R δ F H ∈ Set.Icc 0 (d * (G.badN (2*R+6) * log 2 + G.n * Clip.lossCap δ)) := by
  have h (i : G.V) := (M.plus_allowed i F H).unit M.hc
  constructor
  · apply mul_nonneg (Nat.cast_nonneg _)
    apply sum_nonneg
    intro i _
    unfold clip_charge;split
    · exact h_nn (h i)
    exact (Clip.loss_bound (h i) hd hd').1
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hi (i : G.V) : M.clip_charge R δ i F H ≤
      (if G.Bad (2*R+6) i then log 2 else 0) + Clip.lossCap δ := by
    unfold clip_charge;split
    · exact (h_le (h i)).trans (le_add_of_nonneg_right (Clip.lossCap_nn hd hd'))
    rw [zero_add]; exact (Clip.loss_bound (h i) hd hd').2
  simpa only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,badN,bad,n] using
    sum_le_sum (s:=univ) fun i _ => hi i

end Model

namespace Step
variable (S : Step G) (M : Model G)

def clip_kept (R : ℕ) (δ : ℝ) (i : G.V) :=
  if G.Bad (2*R+6) i then 0 else
    Clip.smooth (S.p M) δ (M.plusMean i S.F S.H) (M.plusMean i S.F S.after)
def clip_nearPart (R : ℕ) (δ : ℝ) (i : G.V) :=
  if i ∈ G.ball (G.left S.e) (R+1) then S.clip_kept M R δ i else 0
def clip_farPart (R : ℕ) (δ : ℝ) (i : G.V) :=
  if i ∈ G.ball (G.left S.e) (R+1) then 0 else S.clip_kept M R δ i

theorem clip_charge_nn (R : ℕ) (hd : 0 < δ) (i : G.V) :
    0 ≤ S.drop M (M.clip_charge R δ i) := by
  rw [drop] 
  unfold Model.clip_charge
  rw [site_split]
  split
  · exact S.gain_nn M i
  exact Clip.dropLoss_nn (S.prob M) hd ((M.plus_allowed _ _ _).unit M.hc)
    ((M.plus_allowed _ _ _).unit M.hc)

theorem clip_kept_nn (R : ℕ) (hd : 0 < δ) (i : G.V) : 0 ≤ S.clip_kept M R δ i := by
  unfold clip_kept;split
  · exact le_rfl
  exact Clip.smooth_nn (S.prob M) hd ((M.plus_allowed _ _ _).unit M.hc)
    ((M.plus_allowed _ _ _).unit M.hc)

theorem clip_near_nn (R : ℕ) (hd : 0 < δ) : 0 ≤ S.clip_nearPart M R δ := by
  intro i;unfold clip_nearPart; split
  · exact S.clip_kept_nn M R hd i
  exact le_rfl

theorem clip_far_nn (R : ℕ) (hd : 0 < δ) (i : G.V) : 0 ≤ S.clip_farPart M R δ i := by
  unfold clip_farPart; split
  · exact le_rfl
  exact S.clip_kept_nn M R hd i

theorem clip_charge_split (R : ℕ) (δ : ℝ) (i : G.V) : S.siteGain M i =
    S.clip_nearPart M R δ i + S.clip_farPart M R δ i + S.drop M (M.clip_charge R δ i) := by
  have ha : S.clip_nearPart M R δ i + S.clip_farPart M R δ i = S.clip_kept M R δ i := by
    unfold clip_nearPart clip_farPart; split <;> simp
  rw [ha,drop]
  unfold clip_kept Model.clip_charge
  rw [site_split]
  split
  · rw [zero_add]; rfl
  rw [siteGain,Clip.smooth_add,add_comm];rfl

theorem clip_near_le (R : ℕ) (hd : 0 < δ) (i : G.V) : S.clip_nearPart M R δ i ≤ S.siteGain M i := by
  rw [S.clip_charge_split M R δ i]
  exact le_add_of_nonneg_right (S.clip_far_nn M R hd i) |>.trans
    (le_add_of_nonneg_right (S.clip_charge_nn M R hd i))

theorem clip_near_forest (R : ℕ) (δ : ℝ) : G.Forest (supp (S.clip_nearPart M R δ)) := by
  have hs (i : G.V) (h : i ∈ supp (S.clip_nearPart M R δ)) :
      G.close (G.left S.e) (R+1) i ∧ G.Forest (G.ball i (2*R+6)) := by
    rw [mem_supp] at h
    unfold clip_nearPart clip_kept at h
    split at h
    next hi =>
      split at h
      next => exact (lt_irrefl _ h).elim
      next hh => exact ⟨mem_ball.mp hi,of_not_not hh⟩
    exact (lt_irrefl _ h).elim
  intro T ht hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hc,hf⟩ := hs _ (ht hi)
  apply hf T _ ⟨_,hi⟩
  intro j hj
  exact mem_ball.mpr (((close_symm hc).trans (hs _ (ht hj)).1).mono (by omega))

theorem clip_charge_total (hd : G.bounded d) (R : ℕ) (hδ : 0 < δ) :
    (∑ i, ((G.degree i:ℝ)-1) * S.siteGain M i) ≤
      (∑ i, ((G.degree i:ℝ)-1) * S.clip_nearPart M R δ i) +
      d * (∑ i, S.clip_farPart M R δ i) + S.drop M (M.clip_reserve d R δ) := by
  unfold Model.clip_reserve
  rw [drop_mul,S.drop_sum M (M.clip_charge R δ),Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h1 : (G.degree i:ℝ)-1 ≤ d := (sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr (hd i))
  rw [S.clip_charge_split M R δ i,mul_add,mul_add]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 (S.clip_far_nn M R hδ _)))
    (mul_le_mul_of_nonneg_right h1 (S.clip_charge_nn M R hδ _))

theorem clip_far_point (hR : 0 < R) (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hδ : 0 < δ) (i : G.V) :
    S.clip_farPart M R δ i ≤
    (2/δ * (S.p M * (1-S.p M)) * ((2*Model.coeff M.c/η)/R * S.totalJump M)) * S.siteJump M i := by
  have hp := mul_nonneg (S.prob M).1 (sub_nonneg.mpr (S.prob M).2)
  have ha := S.site_nn M i
  have ht := S.total_nn M
  have hc := M.coeff_pos
  have hn : 0 ≤ (2/δ * (S.p M * (1-S.p M)) * ((2*Model.coeff M.c/η)/R * S.totalJump M)) *
      S.siteJump M i := by positivity
  unfold clip_farPart
  split
  · exact hn
  next hh =>
    unfold clip_kept
    split
    · exact hn
    have hs : S.siteJump M i ≤ (2*Model.coeff M.c/η)/R * S.totalJump M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (R:ℝ)),mul_comm]
      exact S.separated M hη hη' hb hh
    refine (Clip.smooth_le (S.prob M) hδ ((M.plus_allowed _ _ _).unit M.hc)
      ((M.plus_allowed _ _ _).unit M.hc)).trans ?_
    change 2*(S.p M*(1-S.p M)*(S.siteJump M i)^2/δ) ≤ _
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs ha)
      (show 0 ≤ 2/δ*(S.p M*(1-S.p M)) by positivity)
    convert hl using 1 <;> ring

theorem clip_far_sum (hR : 0 < R) (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hδ : 0 < δ) (d : ℕ) :
    d * (∑ i, S.clip_farPart M R δ i) ≤ rateCost d R M.c η δ * S.drop M M.variance := by
  have hp := mul_nonneg (S.prob M).1 (sub_nonneg.mpr (S.prob M).2)
  have ht := S.total_nn M
  have hc := M.coeff_pos
  have hs := sum_le_sum (s:=univ) fun i _ => S.clip_far_point M hR hη hη' hb hδ i
  rw [← Finset.mul_sum] at hs
  have hu : ∑ i, S.siteJump M i ≤ S.totalJump M := by
    rw [S.total_eq];exact le_add_of_nonneg_left (S.size_nn M)
  rw [budget,rateCost]
  exact (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    (Nat.cast_nonneg d)).trans_eq (by ring)

/-- One entropy step. The input y is the actual drop at each edge.
Its three projections suffice. -/
theorem clip_entropy_step (hd : G.bounded d) (hR : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) (hδ : 0 < δ) (y : G.E → ℝ)
    (hy : h (S.p M) ≤ y S.e) (hl : ∀ e, S.siteGain M (G.left e) ≤ y e)
    (hr : ∀ e, S.siteGain M (G.right e) ≤ y e) :
    h (S.p M) ≤ (∑ e, y e) - (∑ i, ((G.degree i:ℝ)-1)*S.siteGain M i) +
      S.drop M (M.clip_reserve d R δ) + rateCost d R M.c η δ * S.drop M M.variance := by
  have he := oriented_edge S.e _ (S.clip_near_nn M R hδ) (S.clip_near_forest M R δ) y _ hy
    (fun e => (S.clip_near_le M R hδ _).trans (hl e)) (fun e => (S.clip_near_le M R hδ _).trans (hr e))
  linarith only [he,S.clip_far_sum M hR hη hη' hb hδ d,S.clip_charge_total M hd R hδ]

end Step
namespace Model
variable (M : Model G)
theorem clip_bethe_drop (S : Step G) {d R : ℕ} {η δ : ℝ} (hd : G.bounded d) (hR : 0 < R)
    (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η) (hδ : 0 < δ) :
    h (S.p M) ≤ S.drop M M.betheH + S.drop M (M.clip_reserve d R δ) +
      rateCost d R M.c η δ * S.drop M M.variance := by
  let y (e : G.E) := S.drop M (fun F H => (M.belief e F H).H)
  have h1 : h (S.p M) ≤ y S.e := by
    have hh := Mix.data (S.prob M) (M.belief_mix S S.e) Obs.bit
    rw [M.bit_closed S.fresh S.unpinned,Step.after,bit_open,info_bit] at hh
    exact hh
  have hl (e : G.E) : S.siteGain M (G.left e) ≤ y e := by
    have hh := Mix.data (S.prob M) (M.belief_mix S e) Obs.first
    rw [left_belief,left_belief] at hh
    exact hh
  have hr (e : G.E) : S.siteGain M (G.right e) ≤ y e := by
    have hh := Mix.data (S.prob M) (M.belief_mix S e) Obs.second
    rw [right_belief,right_belief] at hh
    exact hh
  have he := S.clip_entropy_step M hd hR hη hη' hb hδ y h1 hl hr
  unfold betheH
  rw [Step.drop_sub,S.drop_sum M (fun e F H => (M.belief e F H).H),
    S.drop_sum M (fun i F H => ((G.degree i:ℝ)-1)*h (M.plusMean i F H))]
  simp only [Step.drop_mul,S.drop_site]
  exact he


def clip_bound (d R : ℕ) (η δ : ℝ) (F H : Finset G.E) :=
  M.localValue F H + M.clip_reserve d R δ F H + rateCost d R M.c η δ * M.variance F H +
    residual G d R M.c η

theorem clip_bound_drop {d : ℕ} (hd : G.bounded d) (hr : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) {δ : ℝ} (hδ : 0 < δ) (S : Step G) :
    S.drop M M.target ≤ S.drop M (M.clip_bound d R η δ) := by
  unfold clip_bound
  rw [Step.drop_add,Step.drop_const,add_zero,Step.drop_add,Step.drop_add,Step.drop_mul,
    M.local_drop,M.target_drop]
  exact M.clip_bethe_drop S hd hr hη hη' hb hδ

theorem clip_induction_bound {d : ℕ} (hd : G.bounded d) (hr : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (F H : Finset G.E) (hf : Disjoint F H) :
    M.target F H ≤ M.clip_bound d R η δ F H := by
  induction F using Finset.induction_on generalizing H with
  | empty =>
    have hv : M.variance ∅ H = 0 := by
      unfold variance Dist.var; rw [law_empty,law_empty,sub_self]
    rw [clip_bound,hv,mul_zero,add_zero]
    exact (M.residual_bound hd hη hb R H).trans
      (add_le_add (le_add_of_nonneg_right (M.clip_reserve_bounds d R hδ hδ' ∅ H).1) le_rfl)
  | @insert e F he ih =>
    rw [disjoint_insert_left] at hf
    let S : Step G := ⟨F,H,e,he,hf.1⟩
    have hh := M.clip_bound_drop hd hr hη hη' hb hδ S
    have hp : Disjoint F S.after := disjoint_insert_right.mpr ⟨he,hf.2⟩
    have ht := avg_mono (S.prob M) (ih _ hf.2) (ih _ hp)
    unfold Step.drop at hh
    change M.target S.before S.H ≤ M.clip_bound d R η δ S.before S.H
    change avg _ (M.target S.F S.H) (M.target S.F S.after) ≤
      avg _ (M.clip_bound d R η δ S.F S.H) (M.clip_bound d R η δ S.F S.after) at ht
    linarith only [hh,ht]

theorem clip_budget_bound {d : ℕ} (hd : G.bounded d) (hr : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    M.pressure ≤ M.actual +
      (d * (G.badN (2*R+6)*log 2 + G.n*Clip.lossCap δ) +
       rateCost d R M.c η δ * M.variance univ ∅ + residual G d R M.c η) / G.n := by
  have hh := M.clip_induction_bound hd hr hη hη' hb hδ hδ' univ ∅ (by simp)
  rw [target,part_full,pins,sum_empty,add_zero,clip_bound] at hh
  rw [pressure,P,actual,normSum,← add_div]
  apply div_le_div_of_nonneg_right _ G.n_pos.le
  linarith only [hh,(M.clip_reserve_bounds d R hδ hδ' univ ∅).2]


end Model
end
end Bethe
