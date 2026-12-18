module
public import Selection.LogEvidence

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q : Dist S} {L K : Rate S} {a b : ℝ}
  {u v : S → ℝ} {f g : Dist S → ℝ}

def dev (μ : Trial S) (f : Dist S → ℝ) :=
  av μ fun q => |f q - av μ f|

theorem dev_ct {Z : Type} [TopologicalSpace Z] {m : Z → Trial S}
    (hm : Continuous m) (hf : Continuous f) : Continuous fun z => dev (m z) f :=
  av_vary hm (f := fun z q => |f q - av (m z) f|)
    (((hf.comp continuous_snd).sub (((av_ct hf).comp hm).comp continuous_fst)).abs)

theorem dev_nn (μ : Trial S) (hf : Continuous f) : 0 ≤ dev μ f :=
  (av_mean μ).pos (hf.sub continuous_const).abs (fun _ _ => abs_nonneg _)

theorem dev_scale (μ : Trial S) (f : Dist S → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    dev μ (fun q => s * f q) = s * dev μ f := by
  simp only [dev,av_left,← mul_sub,abs_mul,abs_of_nonneg hs]

theorem dev_compare (μ : Trial S) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q, f q ≤ g q) : dev μ f ≤ dev μ g + 2 * (av μ g - av μ f) := by
  let d := av μ g - av μ f
  have hd : 0 ≤ d := sub_nonneg.mpr (av_mono μ hf hg h)
  have he (q : Dist S) :
      |f q - av μ f| ≤ |g q - av μ g| + (g q - f q) + d := by
    have hu := abs_le.mp (le_refl |g q - av μ g|)
    unfold d at *
    exact abs_le.mpr ⟨by linarith [h q],by linarith [h q]⟩
  have cg : Continuous (fun q => |g q - av μ g|) := (hg.sub continuous_const).abs
  have ch : Continuous (fun q => g q - f q) := hg.sub hf
  have hh := av_mono μ (hf.sub continuous_const).abs
    ((cg.add ch).add continuous_const) he
  change av μ (fun q => |f q - av μ f|) ≤
    av μ (fun q => |g q - av μ g| + (g q - f q) + d) at hh
  rw [av_add μ (f := fun q => |g q - av μ g| + (g q - f q))
    (cg.add ch) continuous_const,av_const,av_add μ cg ch,av_sub μ hg hf] at hh
  unfold d at hh
  unfold dev
  linarith

theorem Valid.cost_point_dev (k : Valid K a) (p : Dist S) (c d : ℝ) (hu : 0 ≤ u) :
    weighted p (fun q => |cost q K - (d-c)|) u ≤
      observe K (logDev d) u + logDev c u := by
  have hb := k.observe_abs (growth_score.sub (growth_total.left d)) hu
  rw [k.observe_sub growth_score (growth_total.left d),k.observe_left total_ct,
    k.observe_total,k.cost_decomp p hu,weighted_eq p _ hu] at hb
  rw [weighted_eq p _ hu,← abs_of_nonneg (total_nn hu),← abs_mul]
  have he : total u * (cost (posterior p u) K - (d-c)) =
      (score u + total u * cost (posterior p u) K - d * total u) - (score u - c * total u) :=
    by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add_left hb _)

theorem Valid.cost_dev (r : Valid L b) (k : Valid K a) (p : Dist S) :
    dev (update p L) (fun q => cost q K) ≤ err p (L + K) + err p L := by
  let d := cost p (L + K)
  let c := cost p L
  have he : av (update p L) (fun q => cost q K) = d-c := by
    unfold c d
    rw [r.cost_rate k p,add_sub_cancel_left]
  have hc : Continuous (fun q => |cost q K - (d-c)|) := (k.cost_ct.sub continuous_const).abs
  rw [dev,he,r.update_test p hc]
  have hh := r.observe_le (growth_weighted p hc) ((k.observe_growth (growth_logDev d)).add
    (growth_logDev c)) (u := p) p.nn (fun _ hu => k.cost_point_dev p c d hu)
  rwa [r.observe_add (k.observe_growth (growth_logDev d)) (growth_logDev c),
    ← r.observe_rate k (growth_logDev d)] at hh

theorem Valid.gain_dev (r : Valid L b) (k : Valid K a) (p : Dist S) :
    dev (update p L) (gain K) ≤ err p (L + K) + err p L +
      2 * (av (update p (L+K)) (gain K) - av (update p L) (gain K)) := by
  have hc := dev_compare (update p L) k.gain_ct k.cost_ct fun q => (k.cost_bounds q).1
  have ht := (r.cost_add_bounds k p).2
  rw [r.cost_rate k p] at ht
  linarith [r.cost_dev k p]

theorem Valid.gain_dev_scale (r : Valid L b) (k : Valid K a) (p : Dist S)
    {s : ℝ} (hs : 0 ≤ s) :
    s * dev (update p L) (gain K) ≤ err p (L + s • K) + err p L +
      2 * s * (av (update p (L+s • K)) (gain K) - av (update p L) (gain K)) := by
  have hh := r.gain_dev (k.scale hs) p
  have he : gain (s • K) = fun q => s * gain K q := rfl
  rw [he,dev_scale _ _ hs,av_left,av_left] at hh
  linarith

end
end Selection

