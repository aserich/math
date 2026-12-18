module
public import Selection.Represent

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q : Dist S} {L K : Rate S} {a b : ℝ}
  {u v : S → ℝ} {f g : Dist S → ℝ}

theorem weighted_indep (p q : Dist S) (f : Dist S → ℝ) (u : S → ℝ) :
    weighted p f u = weighted q f u := by
  unfold weighted
  rcases (total_nn (cone_nn u)).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  have he : posterior p (cone u) = posterior q (cone u) := Dist.ext fun i => by
    rw [post_apply p (cone_nn u) h,post_apply q (cone_nn u) h]
  rw [he]

theorem weighted_add (p : Dist S) (f g : Dist S → ℝ) :
    weighted p (fun q => f q + g q) = fun u => weighted p f u + weighted p g u := by
  ext u
  simp only [weighted,mul_add]

theorem weighted_left (p : Dist S) (f : Dist S → ℝ) (x : ℝ) :
    weighted p (fun q => x * f q) = fun u => x * weighted p f u := by
  ext u
  exact mul_left_comm _ _ _

theorem weighted_mono (p : Dist S) (h : ∀ x, f x ≤ g x) (u : S → ℝ) :
    weighted p f u ≤ weighted p g u :=
  mul_le_mul_of_nonneg_left (h _) (total_nn (cone_nn _))

theorem Valid.weighted_one (r : Valid L b) (p : Dist S) :
    observe L (weighted p fun _ => 1) p = 1 := by
  rw [r.observe_eq (growth_weighted p continuous_const) growth_total (u := p) p.nn
    (fun _ h => by rw [weighted_eq p _ h,mul_one]), r.observe_total,total_dist]

theorem Valid.unit (r : Valid L b) (p : Dist S) :
    UnitEval (fun f => observe L (weighted p f) p) where
  add := by
    intro f g hf hg
    rw [weighted_add,r.observe_add (growth_weighted p hf) (growth_weighted p hg)]
  left := by
    intro c f hf
    rw [weighted_left,r.observe_left (weighted_ct p hf)]
  mono := by
    intro f g hf hg h
    exact r.observe_le (growth_weighted p hf) (growth_weighted p hg) p.nn
      fun u _ => weighted_mono p h u
  one := r.weighted_one p

/-- The posterior law, integrating against the true observation probabilities. -/
def update (p : Dist S) (L : Rate S) : Trial S :=
  lawOf p fun f => observe L (weighted p f) p

def cost (p : Dist S) (L : Rate S) := cloud p L score

theorem Valid.update_test (r : Valid L b) (p : Dist S) (hf : Continuous f) :
    av (update p L) f = observe L (weighted p f) p :=
  av_lawOf p (r.unit p) hf

theorem Valid.update_test' (r : Valid L b) (p q : Dist S) (hf : Continuous f) :
    av (update p L) f = observe L (weighted q f) p := by
  rw [r.update_test p hf,funext (weighted_indep p q f)]

theorem Valid.update_bary (r : Valid L b) (p : Dist S) : Bary p (update p L) := by
  intro i
  have h := Dist.continuous_apply i
  rw [r.update_test p h, r.observe_eq (growth_weighted p h) (growth_coord i) (u := p)
    p.nn (fun _ hv => weighted_coord p hv i),r.observe_probe]

@[simp] theorem update_zero (p : Dist S) : update p 0 = pureLaw p := by
  apply av_ext
  intro f hf
  rw [(Valid.zero (b := 1) le_rfl).update_test p hf,observe_zero,weighted_dist,av_pure]

@[simp] theorem cost_zero (p : Dist S) : cost p 0 = 0 := by
  rw [cost,cloud_eq,observe_zero,score,total_dist,log_one,mul_zero]

theorem Varies.cost_ct {Z : Type} [TopologicalSpace Z] {G : Z → Rate S}
    (r : Varies G) (s : ∀ z, Valid (G z) b) {p : Z → Dist S} (hp : Continuous p) :
    Continuous fun z => cost (p z) (G z) :=
  Varies.observe_ct @r s (continuous_subtype_val.comp hp) growth_score

theorem Varies.update_ct {Z : Type} [TopologicalSpace Z] {G : Z → Rate S}
    (r : Varies G) (s : ∀ z, Valid (G z) b) {p : Z → Dist S} (hp : Continuous p) :
    Continuous fun z => update (p z) (G z) := by
  apply law_ct
  intro f hf
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc := Varies.observe_ct @r s (continuous_subtype_val.comp hp)
    (growth_weighted (p x) hf)
  exact hc.continuousAt.congr_of_eventuallyEq (Eventually.of_forall fun z =>
    (s z).update_test' _ _ hf)

theorem Valid.cost_ct (r : Valid L b) : Continuous fun p => cost p L :=
  Varies.cost_ct (G := fun _ : Dist S => L) (p := id) r.fixed (fun _ => r) continuous_id

theorem Valid.update_ct (r : Valid L b) : Continuous fun p => update p L :=
  Varies.update_ct (G := fun _ : Dist S => L) (p := id) r.fixed (fun _ => r) continuous_id

theorem score_scale (u : S → ℝ) (x : ℝ) :
    score (x • u) = x * score u + (x * log x) * total u := by
  unfold score
  rw [total_scale]
  by_cases hx : x = 0
  · simp [hx]
  by_cases ht : total u = 0
  · simp [ht]
  rw [log_mul hx ht]
  ring

end
end Selection

