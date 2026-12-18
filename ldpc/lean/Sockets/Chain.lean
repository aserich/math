module
public import Sockets.Reading

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable [Fintype S] {p q : Dist S} {f g : Dist S → ℝ} {μ ν : Trial S}

theorem Chan.chain_at (r : Chan L b) (p : Dist S) (hu : 0 ≤ u) :
    L (fun v => score (u*v)) = score u + weighted p (gain L) u := by
  let q := posterior p u
  have he (v : S → ℝ) :
      score (u*v) = total u * score ((q : S → ℝ)*v) + score u * q.E v := by
    have hh := score_scale ((q : S → ℝ)*v) (total u)
    rw [← smul_mul_assoc,show total u • (q : S → ℝ) = u from post_decomp p hu] at hh
    exact hh
  have hc : Continuous (fun v : S → ℝ => q.E v) :=
    Dist.continuous_E continuous_const continuous_apply
  have hs : Continuous (fun v => score ((q : S → ℝ)*v)) :=
    score_ct.comp (continuous_const.mul continuous_id)
  rw [funext he,r.add (f := fun v => total u * score ((q : S → ℝ)*v)) (g := fun v => score u * q.E v) (continuous_const.mul hs) (continuous_const.mul hc),
    r.left _ hs,r.left _ hc,r.mean_lik,mul_one,← r.information,add_comm,weighted_eq p _ hu]

theorem Chan.out_at (r : Chan L b) (p : Dist S) (hu : 0 ≤ u) (hf : Continuous f) :
    L (fun v => weighted p f (u*v)) = weighted p (fun q => av (out q L) f) u := by
  let q := posterior p u
  rw [weighted_eq p _ hu,r.out_other _ p hf,← r.left _ (wt_ct p _ hf)]
  apply Supports.eq r.supp r.toRules ((weighted_ct _ hf).comp (continuous_const.mul continuous_id))
    (continuous_const.mul (wt_ct _ _ hf))
  intro v hv
  change weighted p f (u*v) = total u * weighted p f ((q : S → ℝ)*v)
  rw [← weighted_scale p f (mul_nonneg (Dist.nn q) (box_nn hv)) (total_nn hu),
    ← smul_mul_assoc,show total u • (q : S → ℝ) = u from post_decomp p hu]

theorem Chan.chain (r : Chan L a) (s : Chan K b) (p : Dist S) :
    gain (L ⋆ₛ K) p = gain L p + av (out p L) (gain K) := by
  have hs : Continuous (fun v => score ((p : S → ℝ)*v)) := score_ct.comp
    (continuous_const.mul continuous_id)
  have hc : Continuous (fun v => K fun w => score ((p : S → ℝ)*(v*w))) :=
    s.vary (f := fun v w => score ((p : S → ℝ)*(v*w)))
      (score_ct.comp (continuous_const.mul (continuous_fst.mul continuous_snd)))
  rw [(r.both s).information,r.information,r.out_test p s.gain_ct,
    ← r.add hs (wt_ct p p s.gain_ct)]
  apply Supports.eq r.supp r.toRules hc (hs.add (wt_ct p p s.gain_ct))
  intro v hv
  simp only [← mul_assoc]
  exact s.chain_at p (mul_nonneg p.nn (box_nn hv))

theorem Chan.tower (r : Chan L a) (s : Chan K b) (p : Dist S) (hf : Continuous f) :
    av (out p (L ⋆ₛ K)) f = av (out p L) (fun q => av (out q K) f) := by
  have h : Continuous (fun q => av (out q K) f) := (av_ct hf).comp s.out_ct
  have hc : Continuous (fun v => K fun w => weighted p f ((p : S → ℝ)*(v*w))) :=
    s.vary (f := fun v w => weighted p f ((p : S → ℝ)*(v*w)))
      ((weighted_ct _ hf).comp (continuous_const.mul (continuous_fst.mul continuous_snd)))
  rw [(r.both s).out_test p hf,r.out_test p h]
  apply Supports.eq r.supp r.toRules hc (wt_ct p p h)
  intro v hv
  simp only [← mul_assoc]
  exact s.out_at p (mul_nonneg p.nn (box_nn hv)) hf

theorem Chan.learn (r : Chan L a) (s : Chan K b) (p : Dist S) :
    Below (out p L) (out p (L ⋆ₛ K)) := by
  intro f hf
  rw [r.tower s p hf.ct]
  exact av_mono _ hf.ct ((av_ct hf.ct).comp s.out_ct) (fun q => bary_jensen (s.bary q) hf)

theorem Chan.adds (r : Chan L a) (s : Chan K b) (p : Dist S) :
    gain L p ≤ gain (L ⋆ₛ K) p := by
  rw [r.chain s]
  exact le_add_of_nonneg_right ((av_mean _).pos s.gain_ct (fun q _ => s.gain_nn q))

theorem Chan.gain_le (r : Chan L a) {C : ℝ} (hc : ∀ x ∈ Set.Icc 0 a, phi x ≤ C)
    (p : Dist S) : gain L p ≤ C :=
  (r.gain_bound p hc).trans_eq (by rw [r.unit,mul_one])

theorem Chan.increment (r : Chan L a) (s : Chan K b) (p : Dist S) {C : ℝ}
    (hc : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) :
    gain (L ⋆ₛ K) p ≤ gain L p + C := by
  rw [r.chain s]
  exact add_le_add le_rfl ((av_mono _ s.gain_ct continuous_const (s.gain_le hc)).trans_eq
    (av_const _ _))
end
end Sockets

