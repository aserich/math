module

public import RowLP.Statement

@[expose] public section

/-! Exact recovery from a one-unit additive approximation. This is
an optimization tolerance on an exactly feasible point. -/

namespace RowLP
open MultiView.Many MultiView.Information Finset Filter Topology
open ProbabilityTheory MeasureTheory Matrix
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def tilt (w : Tuple V I → ℝ) (e : Tuple V I) (s : ℝ) (f : Tuple V I) :=
  w f + (if f = e then s else -s)

theorem tilted_value (a : V) {z : Tuple V I → ℝ} (hz : Rows z)
    (w : Tuple V I → ℝ) (e : Tuple V I) (s : ℝ) :
    value (tilt w e s) z = value w z + 2*s*z e - s*(Fintype.card I:ℝ) := by
  have hc : ∑ f, z f = (Fintype.card I:ℝ) := by
    have h (v : V) : (∑ f, z f) = ∑ i : I, ∑ f, if f v = i then z f else 0 := by
      rw [sum_comm]
      simp
    rw [h a]
    simp [hz.rows]
  have he (f : Tuple V I) : z f * tilt w e s f =
      z f * w f + (if f = e then 2*s*z f else 0) - s*z f := by
    unfold tilt
    split <;> ring
  simp only [value, he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hc,
    sum_ite_eq', mem_univ, ite_true]

variable {a : V} {σ : Orders V I} {w z : Tuple V I → ℝ}

/-- The coordinate error is less than half the objective deficit
whenever the planted plan is robust to all unit perturbations. -/
theorem entry_gap
    (win : ∀ w', (∀ e, |w' e - w e| ≤ 1) → Wins a σ w')
    (hz : Rows z) (hne : z ≠ plan σ (truth a)) (e : Tuple V I) :
    2 * |z e - plan σ (truth a) e| < value w (plan σ (truth a)) - value w z := by
  have h (s : ℝ) (hs : |s| ≤ 1) :
      2*s*z e - 2*s*plan σ (truth a) e < value w (plan σ (truth a)) - value w z := by
    have hp := win (tilt w e s) (by
      intro f
      unfold tilt
      split <;> simpa using hs)
    have hx := hp.2 z hz hne
    rw [tilted_value a hz,tilted_value a hp.1] at hx
    linarith only [hx]
  rcases le_total (z e) (plan σ (truth a) e) with h1|h1
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith only [h (-1) (by norm_num)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith only [h 1 (by norm_num)]

def Approx (a : V) (σ : Orders V I) (w : Tuple V I → ℝ) : Prop :=
  ∀ z, Rows z → value w (plan σ (truth a)) ≤ value w z + 1 →
    ∀ e, (1/2:ℝ) < z e ↔ ∀ v, σ v (e v) = σ a (e a)

theorem threshold
    (win : ∀ w', (∀ e, |w' e - w e| ≤ 1) → Wins a σ w') : Approx a σ w := by
  intro z hz hscore e
  have hclose : |z e - plan σ (truth a) e| < 1/2 := by
    by_cases he : z = plan σ (truth a)
    · rw [he,sub_self,abs_zero]; norm_num
    linarith only [entry_gap win hz he e,hscore]
  have hh := abs_lt.mp hclose
  have ht : plan σ (truth a) e = Statement.planted a σ e := by
    simp only [plan,truth,Statement.planted,funext_iff,MultiView.Many.reindex,
      Equiv.coe_fn_mk,MultiView.Many.diag]
  rw [ht,Statement.planted] at hh
  split at hh
  · next h => exact iff_of_true (by linarith) h
  · next h => exact iff_of_false (by linarith) h

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (C : ∀ n, Joint V (D n))

/-- Same input as the raw ordinary LP. Any feasible plan within one
unit of the objective maximum yields the full matching by thresholding. -/
theorem approximate_recovery
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.normalized (C n)) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          ¬Approx r σ (linear (Raw.coefficients (C n)) Y)})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (Raw.sample_success r C pop weak he info)
  filter_upwards [pop] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩ hs
  apply hbad
  rw [← Raw.same_objective hn, Raw.standardize_display, ← Raw.draw_eq]
  apply threshold
  intro w' hh
  exact RowLP.perturbed σ hs w' hh

end
end RowLP
