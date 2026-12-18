module
public import Selection.XorTrial

@[expose] public section
namespace Selection.Xor
open Real Finset MeasureTheory Filter Topology
noncomputable section

def charged (u : Bits → ℝ) := phi (total u)
theorem charge_growth : Growth charged :=
  (growth_score.sub growth_total).add (growth_const 1)

variable {a t : ℝ} {u : Bits → ℝ}

theorem steps_nonnegative {L : Rate Bits} (r : Valid L 2) (n : ℕ) (hu : 0 ≤ u) :
    0 ≤ steps L n charged u := by
  have he := r.steps_le n (continuous_const (y := (0:ℝ))) charge_growth.ct hu
    (fun _ hv => phi_nn (total_nn hv))
  simpa only [steps,r.batch_const,zero_mul] using he

theorem mark_nn (ha : a ∈ Set.Icc (0:ℝ) 1) (i : Bool) : 0 ≤ mark a i := by
  intro x
  change 0 ≤ if i = x.2 then 1+a else 1-a
  split <;> linarith [ha.1,ha.2]

theorem keep_event (ha : a ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) (hu : 0 ≤ u)
    {n : ℕ} (h : 0 < steps (messages t (W a) trial) n charged (u * mark a true)) :
    0 < steps (messages t (W a) trial) (n+1) charged u := by
  let L := messages t (W a) trial
  have r : Valid L 2 := messages_valid (by norm_num) (bounded ha) ht.le _
  have hf : Continuous (fun v => steps L n charged (u * v)) :=
    (r.steps_ct n charge_growth.ct).comp (continuous_const.mul continuous_id)
  rw [steps_succ,intensity a t hf]
  have h0 := steps_nonnegative r n (mul_nonneg hu (mark_nn ha false))
  have h1 := steps_nonnegative r n (mul_nonneg hu (show (0:Bits → ℝ) ≤ 1 from zero_le_one))
  exact mul_pos ht (add_pos_of_nonneg_of_pos h1 (div_pos (add_pos_of_pos_of_nonneg h h0)
    (by norm_num)))

theorem repeated (ha : 0 < a) :
    0 < charged ((prior : Bits → ℝ) * mark a true * mark a true) := by
  have he : total ((prior : Bits → ℝ) * mark a true * mark a true) = 1 + a^2 := by
    simp [total,Bits,Fintype.sum_prod_type,Pi.mul_apply,fair,mark]
    ring
  rw [charged,he]
  have hx : 1 < 1+a^2 := by simpa using sq_pos_of_pos ha
  have hp := zero_lt_one.trans hx
  have hi := log_lt_sub_one_of_pos (inv_pos.mpr hp)
    (ne_of_lt (inv_lt_one_of_one_lt₀ hx))
  have h := mul_lt_mul_of_pos_left hi hp
  rw [log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at h
  unfold phi
  linarith

theorem trial_positive (ha : a ∈ Set.Ioc (0:ℝ) 1) (ht : 0 < t) :
    0 < bethe prior (W a) t trial := by
  have hb : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  let L := messages t (W a) trial
  have r : Valid L 2 := messages_valid (by norm_num) (bounded hb) ht.le _
  rw [bethe,free_edge,mul_zero,sub_zero,cloud_eq]
  have he : observe L charged prior = observe L score prior := by
    change observe L (fun v => score v - total v + 1) prior = _
    rw [r.observe_add (growth_score.sub growth_total) (growth_const 1),
      r.observe_sub growth_score growth_total,r.observe_total,total_dist,r.observe_const]
    ring
  rw [← he,observe,show drift L = 1 from absent a t,mul_one,evolve]
  refine mul_pos (exp_pos _) ((r.series_sm charge_growth _).tsum_pos (fun i =>
    div_nonneg (steps_nonnegative r i prior.nn) (by positivity)) 2 (div_pos ?_ (by positivity)))
  exact keep_event hb ht prior.nn (keep_event hb ht (mul_nonneg prior.nn (mark_nn hb true))
    (by rw [steps_zero]; exact repeated ha.1))

end
end Selection.Xor

