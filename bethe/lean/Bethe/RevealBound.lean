module
public import Bethe.Residual

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

variable {p a b w : ℝ}

theorem log_split (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w)
    (hp : p = w*b/(a+w*b)) :
    log (a+w*b) = h p + avg p (log a) (log w+log b) := by
  rcases hw.eq_or_lt with hw|hw
  · subst w
    simp [hp,avg,h]
  have ht : 0 < a+w*b := by positivity
  have he : 1-p = a/(a+w*b) := by rw [hp];field_simp;ring
  have h1 : log p = log w + log b - log (a+w*b) := by
    rw [hp,log_div (by positivity) ht.ne',log_mul hw.ne' hb.ne']
  have h2 : log (1-p) = log a - log (a+w*b) := by rw [he,log_div ha.ne' ht.ne']
  unfold h negMulLog avg
  rw [h1,h2];ring

namespace Model
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}


def target (F H : Finset G.E) := log (M.part F H) + M.pins H

theorem target_drop (S : Step G) : S.drop M M.target = h (S.p M) := by
  have he : S.p M = M.w S.e*M.part S.F S.after /
      (M.part S.F S.H + M.w S.e*M.part S.F S.after) := by
    rw [Step.p,chance,M.part_insert S.H S.fresh]; rfl
  have h := log_split (M.part_pos _ _) (M.part_pos _ _) (M.hw _) he
  have hp : M.pins S.after = log (M.w S.e) + M.pins S.H := sum_insert S.unpinned
  rw [Step.drop,target,target,target,hp,Step.before,M.part_insert S.H S.fresh]
  unfold Step.after avg at *
  linarith only [h]

def bound (d R : ℕ) (η δ : ℝ) (F H : Finset G.E) :=
  M.localValue F H + M.reserve d R δ F H + rateCost d R M.c η δ * M.variance F H +
    residual G d R M.c η

theorem bound_drop {d : ℕ} (hd : G.bounded d) (hr : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) {δ : ℝ} (hδ : 0 < δ) (S : Step G) :
    S.drop M M.target ≤ S.drop M (M.bound d R η δ) := by
  unfold bound
  rw [Step.drop_add,Step.drop_const,add_zero,Step.drop_add,Step.drop_add,Step.drop_mul,
    M.local_drop,M.target_drop]
  exact M.bethe_drop S hd hr hη hη' hb hδ

theorem induction_bound {d : ℕ} (hd : G.bounded d) (hr : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (F H : Finset G.E) (hf : Disjoint F H) :
    M.target F H ≤ M.bound d R η δ F H := by
  induction F using Finset.induction_on generalizing H with
  | empty =>
    have hv : M.variance ∅ H = 0 := by
      unfold variance Dist.var; rw [law_empty,law_empty,sub_self]
    rw [bound,hv,mul_zero,add_zero]
    exact (M.residual_bound hd hη hb R H).trans
      (add_le_add (le_add_of_nonneg_right (M.reserve_bounds d R hδ hδ' ∅ H).1) le_rfl)
  | @insert e F he ih =>
    rw [disjoint_insert_left] at hf
    let S : Step G := ⟨F,H,e,he,hf.1⟩
    have hh := M.bound_drop hd hr hη hη' hb hδ S
    have hp : Disjoint F S.after := disjoint_insert_right.mpr ⟨he,hf.2⟩
    have ht := avg_mono (S.prob M) (ih _ hf.2) (ih _ hp)
    unfold Step.drop at hh
    change M.target S.before S.H ≤ M.bound d R η δ S.before S.H
    change avg _ (M.target S.F S.H) (M.target S.F S.after) ≤
      avg _ (M.bound d R η δ S.F S.H) (M.bound d R η δ S.F S.after) at ht
    linarith only [hh,ht]

theorem budget_bound {d : ℕ} (hd : G.bounded d) (hr : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    M.pressure ≤ M.actual +
      (d * (G.badN (2*R+6)*log 2 + G.n*lossCap δ) +
       rateCost d R M.c η δ * M.variance univ ∅ + residual G d R M.c η) / G.n := by
  have hh := M.induction_bound hd hr hη hη' hb hδ hδ' univ ∅ (by simp)
  rw [target,part_full,pins,sum_empty,add_zero,bound] at hh
  rw [pressure,P,actual,normSum,← add_div]
  apply div_le_div_of_nonneg_right _ G.n_pos.le
  linarith only [hh,(M.reserve_bounds d R hδ hδ' univ ∅).2]

end Model
end
end Bethe
