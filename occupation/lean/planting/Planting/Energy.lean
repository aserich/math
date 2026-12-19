module
public import Planting.Cut

@[expose] public section
namespace Occupy.Planting
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

/-- The factor compensates for normalizing by the conditional mean. -/
def estimate (h L : ℕ) (e : Ports n d ≃ Ports m k) :=
  exp (drift d k h) * (exp (-drift d k (h+L)) * generating (h+L) (signal k) e)

theorem estimate_eq (X : Batch r s d) (h L : ℕ) (e : Wire X) :
    estimate h L e = exp (drift d (r+s) h) * predictor (h+L) X e := rfl

theorem estimate_limit (P : Params r s d) (h L : ℕ) :
    Tendsto (fun X => av (avoid h X) (fun e => estimate h L e ^ 2)) (large r s d)
      (𝓝 (budget d (r+s) (h+L) / budget d (r+s) h)) := by
  let k := r+s
  have E := ((conditional_pgf P h L (doubled k)).const_mul (exp (-(2 * drift d k (h+L))))).const_mul
    (exp (drift d k h)^2)
  have he : exp (drift d k h)^2 * (exp (-(2 * drift d k (h+L))) *
      exp (activity d k 1 (h+L) (doubled k) - activity d k 1 h (doubled k))) =
        budget d k (h+L) / budget d k h := by
    rw [sq,← exp_add,← exp_add,← exp_add,budget,budget,← exp_sub,← drift_square,← drift_square]
    congr 1
    ring
  change Tendsto _ _ (𝓝 (budget d k (h+L) / budget d k h))
  rw [← he]
  refine E.congr fun X => ?_
  rw [← mul_av,← mul_av]
  exact av_congr fun e _ => by rw [estimate_eq X,mul_pow,predicted_square]

theorem sq_add_le (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
  nlinarith only [sq_nonneg (x-y)]

def scaled (S : ∀ X : Batch r s d, Finset (Wire X)) (X : Batch r s d) (e : Wire X) :=
  Z X e / av (S X) (Z X)

theorem scaled_eq (S : ∀ X : Batch r s d, Finset (Wire X)) (X : Batch r s d) (e : Wire X) :
    scaled S X e = Y X e / av (S X) (Y X) := by
  unfold Y
  rw [av_div,div_div_div_cancel_right₀ (firstZ_pos X).ne']
  rfl

theorem estimate_error (S : ∀ X : Batch r s d, Finset (Wire X)) (X : Batch r s d) (h L : ℕ) :
    av (S X) (fun e => (scaled S X e - estimate h L e)^2) ≤
      (2*((av (S X) (Y X))⁻¹-exp (drift d (r+s) h))^2 *
        av univ (fun e => Y X e ^ 2) +
      2*exp (drift d (r+s) h)^2 * gapSq (h+L) X) /
        prob univ (fun e => e ∈ S X) := by
  let a := (av (S X) (Y X))⁻¹
  let b := exp (drift d (r+s) h)
  refine (av_restrict (S X) (fun e => sq_nonneg _)).trans ?_
  apply div_le_div_of_nonneg_right _ (prob_nn _ _)
  rw [gapSq,← mul_av,← mul_av,← av_add]
  apply av_mono
  intro e _
  rw [scaled_eq,div_eq_inv_mul,estimate_eq X]
  let u := Y X e
  let v := predictor (h+L) X e
  change (a*u-b*v)^2 ≤ 2*(a-b)^2*u^2+2*b^2*(u-v)^2
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  exact (sq_add_le _ _).trans_eq (by ring)

theorem close_scaled (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    (S : ∀ X : Batch r s d, Finset (Wire X))
    (hm : Tendsto (fun X => av (S X) (Y X)) (large r s d) (𝓝 (exp (-drift d (r+s) h))))
    (hp' : Tendsto (fun X => prob univ (fun e => e ∈ S X)) (large r s d)
      (𝓝 (noRate d (r+s) h)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ X in large r s d,
      av (S X) (fun e => (scaled S X e - estimate h L e)^2) < ε := by
  let b := exp (drift d (r+s) h)
  let p := noRate d (r+s) h
  have hp : 0 < p := exp_pos _
  let R := secondLimit r s d
  have hh : Tendsto (fun L => budget d (r+s) (h+L)) atTop (𝓝 R) :=
    (budget_limit P sub).comp (tendsto_atTop_mono (fun x => Nat.le_add_left x h) tendsto_id)
  have he := ((hh.const_sub R).const_mul (2*b^2)).div_const p
  rw [sub_self,mul_zero,zero_div] at he
  filter_upwards [he.eventually (gt_mem_nhds hε)] with L hL
  have h1 := (hm.inv₀ (exp_pos _).ne').sub_const b
  rw [exp_neg, inv_inv,show exp (drift d (r+s) h) = b from rfl,sub_self] at h1
  have he' := (((((h1.pow 2).const_mul 2).mul (wiring_second P sub))).add
    ((gapSq_limit P sub (h+L)).const_mul (2*b^2))).div hp' hp.ne'
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_add] at he'
  filter_upwards [he'.eventually (gt_mem_nhds hL)] with X hx
  exact (estimate_error S X h L).trans_lt hx

theorem estimate_close (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ X in large r s d,
      av (avoid h X) (fun e => (normalized h X e - estimate h L e)^2) < ε :=
  close_scaled P sub h (avoid h) (tiltMass_limit P h) (avoid_limit P h) hε

end
end Occupy.Planting
