module

public import MultiView.ManyCuts

@[expose] public section

/-!
Recovery for every fixed finite nonempty set of views. All coordinates
have known population covariance. All row orders, all fractional competitors
and all perturbations up to one unit are covered by one probability bound.
-/

namespace MultiView.Many
open MultiView.Gaussian MultiView.Information Matrix Finset Real Filter Topology
open ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {D : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (a : V) (C : ∀ n, Joint V (D n))

/-- For every fixed positive margin over the cut-information threshold,
the LP recovers the hidden alignment even with input-dependent errors of
one unit in each complete tuple cost. -/
theorem exact_recovery
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ (σ : Orders V (Fin n)) (w : Tuple V (Fin n) → ℝ),
         (∀ e, |w e - costs (pairs (C n)) (display σ (synth (Fin n) (C n) *ᵥ x.ofLp)) e| ≤ 1) ∧
          ¬WinsFor a σ w}) atTop (𝓝 0) := by
  have cross' : ∀ᶠ n in atTop, Cross (synth (Fin n) (C n)) (pairs (C n)) := by
    filter_upwards [pop] with n hn
    exact cross hn
  have close' (h : ℝ) (hh : 0 < h) : ∀ᶠ n in atTop, Close (synth (Fin n) (C n)) h := by
    filter_upwards [pop, weak h hh] with n hn hs
    exact close hn hs
  have result := gaussian a (fun n => synth (Fin n) (C n)) (fun n => pairs (C n))
    cross' close' he (cut_signal C pop weak he info)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) result
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ, w, h, hbad⟩ hs
  exact hbad (perturbed σ hs w h)

variable {I : Type*}

def rounded (w : Tuple V I → ℝ) (e : Tuple V I) : ℤ := ⌊w e⌋

omit [Fintype V] [LinearOrder V] in
theorem rounding (w : Tuple V I → ℝ) (e : Tuple V I) :
    |(rounded w e:ℝ) - w e| ≤ 1 := by
  unfold rounded
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (w e)],
    by linarith [Int.floor_le (w e)]⟩

/-- Both the original and the integer-rounded LP objectives select the
correct assignment uniquely. The probability bound is simultaneous over
all shuffles. The LP and both objectives are independent of the margin. -/
theorem exact_and_rounded
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          let w := costs (pairs (C n)) Y
          ¬ (WinsFor a σ w ∧ WinsFor a σ (fun e => (rounded w e:ℝ)))})
        atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) (exact_recovery a C pop weak he info)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ, hbad⟩
  let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
  let w := costs (pairs (C n)) Y
  by_cases hp : WinsFor a σ w
  · exact ⟨σ, _, rounding w, fun hi => hbad ⟨hp, hi⟩⟩
  · exact ⟨σ, w, fun e => by simp [w, Y], hp⟩

end
end MultiView.Many
