module
public import Dilute.Model
public import Dilute.Estimates

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

def paid (u : Bool → ℝ) := phi (total u)
theorem paid_growth : Growth paid :=
  (growth_score.sub growth_total).add (growth_const 1)

theorem charges_nn {L : Rate Bool} (r : Valid L 2) (n : ℕ) {u : Bool → ℝ} (hu : 0 ≤ u) :
    0 ≤ series L paid u n := by
  have he := r.steps_le n (continuous_const (y := (0:ℝ))) paid_growth.ct hu
    (fun _ hv => phi_nn (total_nn hv))
  refine div_nonneg ?_ (by positivity)
  simpa only [steps,r.batch_const,zero_mul] using he

/-- Only the observation of two reports from the rare stream is charged. -/
theorem event_two {L : Rate Bool} (r : Valid L 2) :
    exp (-mass L) * series L paid ((prior : Bool → ℝ) * drift L) 2 ≤ cost prior L := by
  have he : observe L paid prior = observe L score prior := by
    change observe L (fun v => score v - total v + 1) prior = _
    rw [r.observe_add (growth_score.sub growth_total) (growth_const 1),
      r.observe_sub growth_score growth_total,r.observe_total,total_dist,r.observe_const]
    ring
  rw [cost,cloud_eq,← he,observe,evolve]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (r.series_sm paid_growth _).le_tsum 2
    (fun i _ => charges_nn r i (mul_nonneg prior.nn (drift_nn L)))

def like (a s : ℝ) :=
  ((1+a)^2*exp (-(s*a)) + (1-a)^2*exp (s*a))/2

theorem point_two {a s : ℝ} (ha : |a| ≤ 1) (hs : 0 ≤ s) :
    exp (-s) * (s^2/2) * phi (like a s) ≤ cost prior (s • Selection.point (mark a 1)) := by
  have r := (Valid.point (by norm_num) (mark_ok ha (by norm_num : |(1:ℝ)| ≤ 1))).scale hs
  have h := event_two r
  let L : Rate Bool := s • Selection.point (mark a 1)
  have he : total (((prior : Bool → ℝ) * drift L) * mark a 1 * mark a 1) = like a s := by
    simp [L,total,fair,mark,drift,Selection.point,like]
    ring
  change exp (-mass L) * series L paid ((prior : Bool → ℝ) * drift L) 2 ≤ cost prior L at h
  have e : mass L = s := by simp [L,mass,Selection.point]
  have z : series L paid ((prior : Bool → ℝ) * drift L) 2 = s^2/2 * phi (like a s) := by
    rw [series,steps_succ,← he]
    simp only [L,Pi.smul_apply,smul_eq_mul,Selection.point,steps_one,paid]
    norm_num [Nat.factorial]
    ring
  rw [e,z,← mul_assoc] at h
  exact h

theorem like_bound (a s : ℝ) : 1 + a^2*(1-2*s) ≤ like a s := by
  unfold like
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(s*a))) (sq_nonneg (1+a)),
    mul_le_mul_of_nonneg_left (add_one_le_exp (s*a)) (sq_nonneg (1-a))]

theorem phi_incr {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : phi x ≤ phi y := by
  refine rise (f:=phi) h phi_ct.continuousOn ?_
  intro z hz
  exact ⟨_,dphi (zero_lt_one.trans (hx.trans_lt hz.1)),log_nonneg (hx.trans hz.1.le)⟩

theorem point_floor {a s : ℝ} (ha : |a| ≤ 1) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    (1-s) * (s^2/2) * phi (1+a^2*(1-2*s)) ≤ cost prior (s • Selection.point (mark a 1)) := by
  have h : 0 ≤ a^2*(1-2*s) := mul_nonneg (sq_nonneg _) (by linarith [hs.2])
  refine le_trans ?_ (point_two ha hs.1)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-s)])
    (by positivity)) (phi_incr (by linarith) (like_bound a s)) (phi_nn (by linarith)) (by positivity)

end
end Selection.Dilute
