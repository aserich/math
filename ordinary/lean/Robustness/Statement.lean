module
public import Robustness.Limits

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Sharp stability of the unmodified assignment program.
The cut and its energy can be chosen arbitrarily among minimizers.
In particular, no regularity of the minimizing cut in n is needed. -/

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (C : ∀ n, Joint V (D n))
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, MultiView.Information.Small (Raw.normalized (C n)) h)

include pop weak in
theorem sharp {B : ℕ → Finset V} {a : ℕ → ℝ}
    (cut : ∀ᶠ n in atTop, Minimum (C n) (B n) (a n))
    {ε : ℝ} (he : 0 < ε) (sep : ∀ᶠ n : ℕ in atTop, (4+ε)*log n ≤ a n)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          ¬Bracket r σ (Statement.score (C n) Y) (B n)
            (a n/2-(1+z)*√(a n*log n)) (a n/2-(1-z)*√(a n*log n))})
      atTop (𝓝 0) := by
  have ha : ∀ᶠ n : ℕ in atTop, log n ≤ a n := by
    filter_upwards [sep,eventually_gt_atTop (1:ℕ)] with n hs hn
    have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    exact (le_mul_of_one_le_left hl.le (by linarith : 1 ≤ 4+ε)).trans hs
  have h1 := lower_limit r C pop weak a he sep (cut.mono fun _ h => h.2.2.2) hz
  have h2 := nearest r C pop weak cut ha hz
  have ht := h1.add h2
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [pop,cut] with n hc hm
  refine le_trans ?_ (measureReal_union_le _ _)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  apply or_iff_not_imp_left.mpr
  intro good alt
  apply bad
  rw [same_score σ hc x]
  exact bracket_display r σ hm.1 hm.2.1 (not_not.mp good) alt

theorem floor_bound {ε L : ℝ} (he : 0 < ε) (hb : ε ≤ 1) (hl : 0 ≤ L) :
    ε/8*L ≤ (4+ε)*L/2 - (1+ε/32)*√((4+ε)*L*L) := by
  have hs : √((4+ε)*L*L) ≤ (2+ε/4)*L := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_nonneg (ε*L)]
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+ε/32),
    mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith) hl,mul_nonneg he.le hl]

include pop weak in
theorem logarithmic {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => j.1 ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          ¬Secure (Statement.planted r σ) (Statement.score (C n) Y)
            (min ε 1 / 8 * log n)}) atTop (𝓝 0) := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min he zero_lt_one
  have hr : ∀ᶠ n in atTop, (Raw.normalized (C n)).PosDef :=
    pop.mono fun _ h => Raw.normalized_pos h
  have hi : Sufficient (fun n => Raw.normalized (C n)) δ := by
    filter_upwards [pop,info,eventually_gt_atTop (1:ℕ)] with n hn ht h
    intro B hB hB'
    have hl := log_pos (show (1:ℝ) < n by exact_mod_cast h)
    rw [Raw.normalized_cut hn]
    exact (mul_le_mul_of_nonneg_right
      (show 2+δ ≤ 2+ε by unfold δ;gcongr; exact min_le_left _ _) hl.le).trans (ht B hB hB')
  have sig := cut_signal _ hr weak hd hi
  have low := lower_limit r C pop weak (fun n => (4+δ)*log n) hd
    (Eventually.of_forall fun n => le_rfl) sig (by positivity : 0 < δ/32)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ low
  filter_upwards [pop,eventually_gt_atTop (1:ℕ)] with n hc hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩ good
  apply bad
  rw [same_score σ hc x]
  apply secure_display
  exact weaken good (floor_bound hd (min_le_right _ _) (log_pos (by exact_mod_cast hn)).le)


end
end RowLP.Stability

