module
public import Selection.Multicolor

/-! Exact pair cost and the two-informative-reports bound. -/
@[expose] public section
open Real Finset Filter Topology Selection Selection.Optimizers
noncomputable section
namespace Sparse.Potts
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {a b d θ r : ℝ}

omit [Nonempty Q] in
theorem first (θ : ℝ) (u : Fin 2 → Selection.Dist Q) :
    slice (table Q 2 θ) u 0 = message θ (u 1) := by
  ext i
  rw [single,show (univ.erase (0:Fin 2)) = {1} by decide]
  simp [message,direction]

omit [Nonempty Q] in
theorem second (θ : ℝ) (u : Fin 2 → Selection.Dist Q) :
    slice (table Q 2 θ) u 1 = message θ (u 0) := by
  ext i
  rw [single,show (univ.erase (1:Fin 2)) = {0} by decide]
  simp [message,direction]

omit [Nonempty Q] in
theorem incoming (θ d : ℝ) (μ : Trial Q) (f : (Q → ℝ) → ℝ) :
    messages (d/2) (table Q 2 θ) μ f = d * av μ (fun x => f (message θ x)) := by
  simp [messages,Fin.sum_univ_two,batch,first,second,Fin.cons_zero]
  ring

omit [Nonempty Q] [DecidableEq Q] in
theorem message_ct (θ : ℝ) :
    Continuous (message (Q:=Q) θ) := by
  refine continuous_pi fun i => continuous_const.add (continuous_const.mul
    ((continuous_const.mul (Selection.Dist.continuous_apply i)).sub continuous_const))

theorem pair_cost (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (θ : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    energy (table Q 2 θ) (trial Q r) = r^2 * divergence (Fintype.card Q) (θ/4) := by
  let μ := trial Q r
  have hh : cross (table Q 2 θ) μ μ = 2 * av μ (fun x => probe μ (message θ x)) := by
    simp [cross,Fin.sum_univ_two,batch,first,second,Fin.cons_zero,two_mul]
  have hu : probe μ 1 = 0 := by
    have h (x : Selection.Dist Q) : ridge 1 x = 0 := by
      rw [ridge,show x.E 1 = 1 from x.const _];norm_num [phi]
    rw [probe,funext h,av_const]
  have he (i : Q) : probe μ (factor (θ/2) i) = r * divergence (Fintype.card Q) (θ/4) := by
    rw [probe,trial_eval hr (ridge_p _)]
    simp only [ridge,average,mixed,show θ/2/2=θ/4 by ring,pair_divergence]
    norm_num [phi]
  rw [cross_self,trial_eval hr (f:=fun x => probe μ (message θ x))
    ((probe_ct μ).comp (message_ct θ))] at hh
  simp only [constant,hu,intensity,he,Selection.Dist.const,Nat.cast_ofNat] at hh
  change energy (table Q 2 θ) μ = _
  linarith

def marked (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ s : ℝ) : Rate Q :=
  s • draw (Dist.uniform Q) (factor (θ/2))

theorem matching_marks (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (θ d : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Same (messages (d/2) (table Q 2 θ) (trial Q r))
      (marked Q θ (d*r) + (d*(1-r)) • Selection.point 1) := by
  constructor
  intro f hf
  rw [incoming,trial_eval hr (f:=fun x => f (message θ x)) (hf.comp (message_ct θ))]
  simp only [constant,intensity,marked,Pi.add_apply,Pi.smul_apply,smul_eq_mul,draw,Selection.point]
  ring

theorem marked_valid (H : Window (table Q 2 θ) a b) {s : ℝ} (hs : 0 ≤ s) :
    Valid (marked Q θ s) b := by
  refine (draw_valid _ H.one fun i => ?_).scale hs
  rw [← intensity]
  have hh := slice_mem H.bound (fun _ => pastel i) 0
  rwa [first] at hh

theorem uniform_pair (z : ℝ) (i j : Q) :
    total ((Dist.uniform Q : Q → ℝ)*factor z i*factor z j) = factor (z*z) i j := by
  simpa only [total,Selection.Dist.E,Pi.mul_apply,mul_assoc] using pair_average z z i j

theorem drift_one (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ s : ℝ) :
    drift (marked Q θ s) = 1 := by
  ext j
  have hs : (Dist.uniform Q).E (fun i => 1-factor (θ/2) i j) = 0 := by
    have he (i : Q) : factor (θ/2) i j = factor (θ/2) j i := by simp [factor,eq_comm]
    simp only [he]
    rw [Selection.Dist.sub,Selection.Dist.const,average,sub_self]
  simp only [drift,marked,Pi.smul_apply,smul_eq_mul,draw,hs,mul_zero,exp_zero,Pi.one_apply]

def charge (v : Q → ℝ) := phi (total v)
omit [Nonempty Q] [DecidableEq Q] in
theorem charge_growth : Growth (charge (Q:=Q)) :=
  (growth_score.sub growth_total).add (growth_const 1)

omit [Nonempty Q] [DecidableEq Q] in
theorem two_only {L : Rate Q} (h : Valid L b) (p : Selection.Dist Q) :
    exp (-mass L) * series L charge ((p : Q → ℝ) * drift L) 2 ≤ cost p L := by
  have he : observe L charge p = observe L score p := by
    change observe L (fun v => score v - total v + 1) p = _
    rw [h.observe_add (growth_score.sub growth_total) (growth_const 1),
      h.observe_sub growth_score growth_total,h.observe_total,total_dist,h.observe_const]
    ring
  rw [cost,cloud_eq,← he,observe,evolve]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (h.series_sm charge_growth _).le_tsum 2 fun n _ => ?_
  have hle := h.steps_le n (continuous_const (y := (0:ℝ))) charge_growth.ct
    (mul_nonneg p.nn (drift_nn L)) (fun _ hv => phi_nn (total_nn hv))
  refine div_nonneg ?_ (by positivity)
  simpa only [steps,h.batch_const,zero_mul] using hle

theorem reports_bound (H : Window (table Q 2 θ) a b) {s : ℝ} (hs : 0 ≤ s) :
    exp (-s) * (s^2/2) * divergence (Fintype.card Q) (θ^2/4) ≤
      cost (Dist.uniform Q) (marked Q θ s) := by
  have h := two_only (marked_valid H hs) (Dist.uniform Q)
  have he : series (marked Q θ s) charge (Dist.uniform Q) 2 =
      s^2/2 * divergence (Fintype.card Q) (θ^2/4) := by
    rw [series,steps_succ]
    simp only [marked,Pi.smul_apply,smul_eq_mul,draw,steps_one,charge,uniform_pair,
      pair_divergence,Selection.Dist.const]
    norm_num [Nat.factorial,show θ/2*(θ/2)=θ^2/4 by ring]
    ring
  have hm : mass (marked Q θ s) = s := by simp [marked,mass,draw]
  rw [hm,drift_one,mul_one,he,← mul_assoc] at h
  exact h

theorem trial_bound (H : Window (table Q 2 θ) a b) (hd : 0 ≤ d)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    d*r^2/2 * (exp (-(d*r)) * d * divergence (Fintype.card Q) (θ^2/4) -
      divergence (Fintype.card Q) (θ/4)) ≤
      bethe (Dist.uniform Q) (table Q 2 θ) (d/2) (trial Q r) := by
  have hs := mul_nonneg hd hr.1
  have hv := messages_valid H.one H.bound (show 0 ≤ d/2 by positivity) (trial Q r)
  have hh := (reports_bound H hs).trans ((marked_valid H hs).cost_mono
    (valid_dummy H.one (mul_nonneg hd (sub_nonneg.mpr hr.2))) _)
  rw [← (matching_marks Q θ d hr).cost_eq hv] at hh
  rw [← value_zero,value,zero_add,pair_cost Q _ hr]
  norm_num
  linarith
