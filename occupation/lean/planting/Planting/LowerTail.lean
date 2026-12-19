module
public import Planting.Model

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

theorem small_scaled (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    (S : ∀ X : Batch r s d, Finset (Wire X))
    (hm : Tendsto (fun X => av (S X) (Y X)) (large r s d) (𝓝 (exp (-drift d (r+s) h))))
    (hp' : Tendsto (fun X => prob univ (fun e => e ∈ S X)) (large r s d)
      (𝓝 (noRate d (r+s) h)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ X in large r s d,
      prob (S X) (fun e => Planting.scaled S X e ≤ t) < ε := by
  let a := exp (-drift d (r+s) h)
  let p := noRate d (r+s) h
  have ha : 0 < a := exp_pos _
  have hp : 0 < p := exp_pos _
  obtain ⟨t,ht,ht'⟩ := small_Y P sub (show 0 < ε * (p/2) by positivity)
  refine ⟨t/(2*a),by positivity,?_⟩
  filter_upwards [ht', hm.eventually (lt_mem_nhds ha),
      hm.eventually (gt_mem_nhds (show a < 2*a by linarith)),
      hp'.eventually (lt_mem_nhds (half_lt_self hp))] with X hu hx hx' hs
  have hq := prob_submodel (subset_univ (S X)) (fun e => Y X e ≤ t)
  have hc : prob (S X) (fun e => Y X e ≤ t) < ε := by
    refine lt_of_mul_lt_mul_right (hq.trans_lt (hu.trans ?_)) (prob_nn _ _)
    exact mul_lt_mul_of_pos_left hs hε
  refine lt_of_le_of_lt (prob_mono ?_) hc
  intro e _ he
  rw [Planting.scaled_eq] at he
  exact ((div_le_iff₀ hx).mp he).trans
    ((mul_le_mul_of_nonneg_left hx'.le (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity)))

theorem small_normalized (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ X in large r s d,
      prob (avoid h X) (fun e => normalized h X e ≤ t) < ε :=
  small_scaled P sub h (avoid h) (tiltMass_limit P h) (avoid_limit P h) hε

theorem small_density (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in sizes r s d,
      uniformLaw h (fun e : Instance d (r+s) n => density r h e ≤ t) < ε := by
  obtain ⟨t,ht,hb⟩ := small_normalized P sub h hε
  refine ⟨t,ht,indices_pass P (p:=fun n m => prob (allowed n m d (r+s) h)
    (fun e => density r h e ≤ t) < ε) ?_⟩
  filter_upwards [hb] with X hx
  change prob (avoid h X) (fun e => density r h e ≤ t) < ε
  simp only [density_eq h X]
  exact hx

theorem second_moment (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ) :
    Tendsto (fun n => av (allowed n (d*n/(r+s)) d (r+s) h)
      (fun e => density r h e ^2)) (sizes r s d)
      (𝓝 (secondLimit r s d / budget d (r+s) h)) := by
  refine index_limit P (fun n m => av (allowed n m d (r+s) h) (fun e => density r h e ^2)) ?_
  refine (conditioned_limit P sub h).congr fun X => av_congr fun e _ => ?_
  rw [density_eq h X]

end
end Occupy.Statement
