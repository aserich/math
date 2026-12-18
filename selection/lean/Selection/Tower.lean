module
public import Selection.Channel

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q : Dist S} {L K : Rate S} {a b : ℝ}
  {u v : S → ℝ} {f g : Dist S → ℝ}

omit [Fintype S] in
theorem observe_scale_arg (L : Rate S) (F : (S → ℝ) → ℝ) (x : ℝ) (u : S → ℝ) :
    observe L F (x • u) = observe L (fun v => F (x • v)) u := by
  unfold observe evolve series steps
  simp only [smul_mul_assoc]

theorem Valid.observe_score_scale (r : Valid L b) (u : S → ℝ) (x : ℝ) :
    observe L score (x • u) =
      x * observe L score u + (x * log x) * total u := by
  rw [observe_scale_arg]
  simp only [score_scale]
  rw [r.observe_add (growth_score.left x) (growth_total.left (x * log x)),
    r.observe_left score_ct,r.observe_left total_ct,r.observe_total]

theorem Valid.observe_pay_scale (r : Valid L b) (p : Dist S)
    (hf : Continuous f) (hu : 0 ≤ u) (ha : 0 ≤ a) :
    observe L (weighted p f) (a • u) = a * observe L (weighted p f) u := by
  let c : S → ℝ := fun _ => a
  have h := growth_weighted p hf
  have he (w : S → ℝ) : w * c = a • w := funext fun _ => mul_comm _ _
  rw [← he,observe_translated,← r.observe_left h.ct]
  exact r.observe_eq (h.translated c) (h.left a) hu fun w hw => by
    rw [he, weighted_scale p f hw ha]

theorem post_decomp (p : Dist S) (hu : 0 ≤ u) :
    total u • (posterior p u : S → ℝ) = u :=
  funext fun i => post_mul p hu i

theorem Valid.cost_decomp (r : Valid L b) (p : Dist S) (hu : 0 ≤ u) :
    observe L score u = score u + weighted p (fun q => cost q L) u := by
  have h := r.observe_score_scale (posterior p u) (total u)
  rw [post_decomp p hu,total_dist,mul_one] at h
  rw [weighted_eq p _ hu,h,add_comm]
  rfl

theorem Valid.pay_decomp (r : Valid L b) (p : Dist S) (hu : 0 ≤ u)
    (hf : Continuous f) :
    observe L (weighted p f) u = weighted p (fun q => av (update q L) f) u := by
  have h := r.observe_pay_scale p hf (u := posterior p u)
    (Dist.nn (posterior p u)) (total_nn hu)
  rw [post_decomp p hu] at h
  rw [h,weighted_eq p _ hu,r.update_test' _ p hf]

theorem Valid.cost_rate (r : Valid L b) (s : Valid K a) (p : Dist S) :
    cost p (L+K) = cost p L + av (update p L) (fun q => cost q K) := by
  change observe (L+K) score p = observe L score p + _
  rw [r.observe_rate s growth_score,r.update_test p s.cost_ct,
    ← r.observe_add growth_score (growth_weighted p s.cost_ct)]
  exact r.observe_eq (s.observe_growth growth_score)
    (growth_score.add (growth_weighted p s.cost_ct)) p.nn fun _ h => s.cost_decomp p h

theorem Valid.tower (r : Valid L b) (s : Valid K a) (p : Dist S)
    (hf : Continuous f) :
    av (update p (L+K)) f = av (update p L) (fun q => av (update q K) f) := by
  have h : Continuous (fun q => av (update q K) f) := (av_ct hf).comp s.update_ct
  have d := (r.widen (le_max_left b a)).plus (s.widen (le_max_right _ _))
  rw [d.update_test p hf,r.observe_rate s (growth_weighted p hf),
    r.update_test p h]
  exact r.observe_eq (s.observe_growth (growth_weighted p hf)) (growth_weighted p h)
    p.nn fun _ hu => s.pay_decomp p hu hf

theorem av_bound (μ : Trial S) (hf : Continuous f)
    {C : ℝ} (h : ∀ q, |f q| ≤ C) : |av μ f| ≤ C := by
  simpa only [mass_av,mul_one] using
    Supports.bound (av_support μ) (av_rules _) hf (fun q _ => h q)

end
end Selection

