module
public import Occupy.EntropyShape

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

theorem gradient_neg (hr : 0 < r) (hs : 0 < s) (hx : 0 < x)
    (h : x < mid r s) : gradient r s x < 0 := by
  have ht := mul_lt_mul_of_pos_left h (show (0:ℝ) < r+s by positivity)
  rw [mid_rule hr hs] at ht
  have he : x^2 < (r-x)*(s-x) := by linarith
  have hp := sub_pos.mpr (h.trans (mid_left hr hs))
  have hq := sub_pos.mpr (h.trans (mid_right hr hs))
  have hg := log_lt_log (sq_pos_of_pos hx) he
  rw [log_mul hp.ne' hq.ne',log_pow] at hg
  push_cast at hg
  unfold gradient
  linarith

theorem loss_dec (hr : 0 < r) (hs : 0 < s) :
    StrictAntiOn (loss r s) (Set.Icc 0 (mid r s)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (loss_cont r s).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(loss_diff hx.1 (hx.2.trans (mid_left hr hs))
    (hx.2.trans (mid_right hr hs))).deriv]
  exact gradient_neg hr hs hx.1 hx.2

theorem loss_pos (hr : 0 < r) (hs : 0 < s) (hx : 0 ≤ x) (h : x < mid r s) :
    0 < loss r s x := by
  have := loss_dec hr hs (show x ∈ Set.Icc 0 (mid r s) from ⟨hx,h.le⟩)
    (show mid r s ∈ Set.Icc 0 (mid r s) from ⟨(mid_pos hr hs).le,le_rfl⟩) h
  rwa [loss_mid hr hs] at this

def leftCoeff (r s d : ℕ) :=
  tiltRate d * (((r:ℝ)+s)/(mid r s)^2)/2

def rightCoeff (r s : ℕ) := (mid r s)^2 / ((r:ℝ)+s-1)/2

theorem rate_quadratic (P : Params r s d) (hc : leftCoeff r s d < c) :
    ∃ δ > 0, ∀ u, |u-mid r s| ≤ δ →
      tiltRate d * loss r s u ≤ c * (u-mid r s)^2 := by
  have he : ∀ᶠ u in 𝓝 (mid r s), HasDerivAt (fun x => tiltRate d * loss r s x)
      (tiltRate d * gradient r s u) u := by
    filter_upwards [lt_mem_nhds (mid_pos P.hr P.hs),gt_mem_nhds (mid_left P.hr P.hs),
                    gt_mem_nhds (mid_right P.hr P.hs)] with u h1 h2 h3
    exact (loss_diff h1 h2 h3).const_mul _
  refine quadratic he ((gradient_diff P.hr P.hs).const_mul (tiltRate d))
    (by simp [loss_mid P.hr P.hs]) (by simp [gradient_mid P.hr P.hs]) ?_
  unfold leftCoeff at hc
  linarith

theorem left_exp (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (ht : 0 < t) (hm : t < mid r s) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ (A : Batch r s d) j, j ∈ support A →
      loc A j ≤ mid r s - t → W A j ≤ B * exp (-(A.m:ℝ)*ε) := by
  obtain ⟨B,hB,hpre⟩ := pre_bound P
  have ha := sub_pos.mpr hm
  have hb : mid r s-t < mid r s := sub_lt_self _ ht
  refine ⟨B,(frac r s - tiltRate d) * loss r s (mid r s-t),hB,
    mul_pos (sub_pos.mpr (P.gap sub)) (loss_pos P.hr P.hs ha.le hb),?_⟩
  intro X i hi hx
  have hu := hx.trans hb.le
  refine (W_tail P hi hu).trans (mul_le_mul (hpre X i) (exp_le_exp.mpr ?_)
    (exp_pos _).le hB.le)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (Nat.cast_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (P.gap sub).le)
  exact (loss_dec P.hr P.hs).antitoneOn ⟨loc_nonneg X i,hu⟩ ⟨ha.le,hb.le⟩ hx
end
end Occupy
