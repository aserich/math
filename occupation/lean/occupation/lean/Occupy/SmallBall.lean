module
public import Occupy.MomentLimit
public import Occupy.Probability

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}

theorem small_cover (hy : y ≤ t) (hx : 0 < x) (ht : 0 < t) :
    1 ≤ 2*t*x⁻¹ + (y-x)^2/t^2 := by
  by_cases h : x ≤ 2*t
  · rw [← div_eq_mul_inv]
    exact ((one_le_div hx).mpr h).trans (le_add_of_nonneg_right (by positivity))
  · have hh : t^2 ≤ (y-x)^2 := by
      rw [← neg_sq (y-x)]
      exact pow_le_pow_left₀ ht.le (by linarith) 2
    exact ((one_le_div (sq_pos_of_pos ht)).mpr hh).trans (le_add_of_nonneg_left (by positivity))

theorem small_probability (P : Params r s d) (L : ℕ) (A : Batch r s d) (ht : 0 < t) :
    prob univ (fun e => Y A e ≤ t) ≤
      2*t * av univ (fun e => (predictor L A e)⁻¹) + gapSq L A / t^2 := by
  rw [gapSq,← av_div,← mul_av,← av_add]
  apply prob_cover
  · intro e _
    have := predictor_pos P L A e
    positivity
  · intro e _ h
    exact small_cover h (predictor_pos P L A e) ht

/-- Uniform in the wiring size after choosing a fixed positive level. -/
theorem small_Y (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ A in large r s d, prob univ (fun e => Y A e ≤ t) < ε := by
  let B := (secondLimit r s d)^2+1
  have hb : 0 < B := by unfold B; positivity
  let t := ε/(4*B)
  have ht : 0 < t := by unfold t; positivity
  have h1 : ∀ᶠ L in atTop, inverseCost d (r+s) L < B := by
    have hu : (secondLimit r s d)^2 < B := lt_add_of_pos_right _ one_pos
    filter_upwards [((budget_limit P sub).pow 2).eventually (gt_mem_nhds hu)] with L h
    exact (drift_inverse P.hk P.hd2 L).trans_lt h
  obtain ⟨L,hL,h2⟩ := (h1.and (project_all P sub
    (show 0 < ε/2*t^2 by positivity))).exists
  refine ⟨t,ht,?_⟩
  filter_upwards [h2,(predictor_inv_limit P L).eventually (gt_mem_nhds hL)] with X h g
  refine (small_probability P L X ht).trans_lt ?_
  have h3 := (div_lt_iff₀ (sq_pos_of_pos ht)).mpr h
  have h4 : 2*t*B=ε/2 := by unfold t; field_simp; ring
  linarith only [h3,h4,mul_lt_mul_of_pos_left g (show 0 < 2*t by positivity)]

theorem Z_nonneg (A : Batch r s d) (e : Wire A) : 0 ≤ Z A e := Nat.cast_nonneg _
theorem Y_nonneg (A : Batch r s d) (e : Wire A) : 0 ≤ Y A e :=
  div_nonneg (Z_nonneg _ _) (firstZ_pos A).le

theorem upper_Y (P : Params r s d) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ A : Batch r s d, prob univ (fun e => t ≤ Y A e) < ε := by
  refine ⟨2/ε,by positivity,fun A => ?_⟩
  have h := prob_markov (S:=univ) (f:=Y A) (fun _ _ => Y_nonneg _ _)
    (show 0 < 2/ε by positivity)
  rw [E_Y P,div_div_eq_mul_div,one_mul] at h
  exact h.trans_lt (half_lt_self hε)

theorem no_solution_high (P : Params r s d) (sup : critical r s < d) :
    Tendsto (fun A => prob univ (fun e => 0 < Z A e)) (large r s d) (𝓝 0) := by
  refine squeeze_zero (fun _ => prob_nn _ _) ?_ (firstZ_vanish P sup)
  intro X
  rw [← E_Z P X]
  apply prob_cover (fun _ _ => Z_nonneg _ _)
  intro e _ h
  have he : 0 < (sol X e).card := by exact_mod_cast (show (0:ℝ) < (sol X e).card from h)
  unfold Z
  exact_mod_cast (show 1 ≤ (sol X e).card from he)
end
end Occupy
