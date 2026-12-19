module

public import RowLP.Gaussian
public import MultiView.ManyResult

@[expose] public section

/-!
The ordinary row-sum LP for any fixed number of Gaussian lists. The
hidden order appears in the probability event and in the evaluator only.
-/

namespace RowLP
open MultiView.Many MultiView.Gaussian MultiView.Information
open Matrix Finset Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

section
variable {I D : Type*} [Fintype I] [DecidableEq I] (σ : Orders V I)

theorem relabel {z : Tuple V I → ℝ} (hz : Rows z) : Rows (plan σ z) := by
  refine ⟨fun e => hz.nonneg _, ?_⟩
  intro a i
  have h := hz.rows a (σ a i)
  rw [← Equiv.sum_comp (reindex σ)] at h
  simpa [plan, MultiView.Many.reindex] using h

def Wins (a : V) (σ : Orders V I) (w : Tuple V I → ℝ) : Prop :=
  Rows (plan σ (truth a)) ∧
    ∀ z, Rows z → z ≠ plan σ (truth a) → value w z < value w (plan σ (truth a))

theorem perturbed {a : V} {W : Tables V I} {η : ℝ} (h : Robust a W η)
    (w : Tuple V I → ℝ) (hh : ∀ e, |w e - weight W (reindex σ e)| ≤ η) :
    Wins a σ w := by
  refine ⟨relabel σ (diagonal_rows a), ?_⟩
  intro z hz hne
  have hinv : plan (inverse σ) z ≠ truth a := by
    intro he
    exact hne ((plan_inverse σ z).symm.trans (congrArg (plan σ) he))
  have he : ∀ e, |plan (inverse σ) w e - weight W e| ≤ η := by
    intro e
    have hv := hh ((reindex σ).symm e)
    rw [Equiv.apply_symm_apply] at hv
    exact hv
  have hs := h _ he _ (relabel (inverse σ) hz) hinv
  rw [← value_inv σ _ (plan (inverse σ) z), ← value_inv σ _ (truth a),
    plan_inverse, plan_inverse] at hs
  exact hs

variable [Fintype D]

/-- Unmodified sum of bilinear scores, including negative terms. -/
def linear (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) :=
  weight (pairValue R Y)

omit [Fintype I] [DecidableEq I] in
theorem linear_formula (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) (e : Tuple V I) :
    linear R Y e = ∑ p : Edge V,
      row Y (p.val.1,e p.val.1) ⬝ᵥ (R p *ᵥ row Y (p.val.2,e p.val.2)) := rfl

omit [Fintype I] [DecidableEq I] in
theorem display_eq (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) (e : Tuple V I) :
    linear R (display σ Y) e = linear R Y (reindex σ e) := rfl

end

variable {D : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (a : V) (C : ∀ n, Joint V (D n))

/-- For every fixed positive margin over the cut-information threshold,
the LP recovers the hidden alignment even with input-dependent errors of
one unit in each complete tuple cost. -/
theorem robust_recovery
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ (σ : Orders V (Fin n)) (w : Tuple V (Fin n) → ℝ),
         (∀ e, |w e - linear (pairs (C n)) (display σ (synth (Fin n) (C n) *ᵥ x.ofLp)) e| ≤ 1) ∧
          ¬Wins a σ w}) atTop (𝓝 0) := by
  have cross' : ∀ᶠ n in atTop, Cross (synth (Fin n) (C n)) (pairs (C n)) := by
    filter_upwards [pop] with n hn
    exact cross hn
  have close' (h : ℝ) (hh : 0 < h) : ∀ᶠ n in atTop, Close (synth (Fin n) (C n)) h := by
    filter_upwards [pop, weak h hh] with n hn hs
    exact close hn hs
  have result := RowLP.gaussian a (fun n => synth (Fin n) (C n)) (fun n => pairs (C n))
    cross' close' he (cut_signal C pop weak he info)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) result
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ, w, h, hbad⟩ hs
  exact hbad (RowLP.perturbed σ hs w h)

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
          let w := linear (pairs (C n)) Y
          ¬ (Wins a σ w ∧ Wins a σ (fun e => (rounded w e:ℝ)))})
        atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) (robust_recovery a C pop weak he info)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ, hbad⟩
  let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
  let w := linear (pairs (C n)) Y
  by_cases hp : Wins a σ w
  · exact ⟨σ, _, rounding w, fun hi => hbad ⟨hp, hi⟩⟩
  · exact ⟨σ, w, fun e => by simp [w, Y], hp⟩

/-- Main theorem. For any fixed positive margin, with probability tending
to one the planted permutation tensor uniquely maximizes the unmodified
linear objective over *all* nonnegative arrays with unit row sums. -/
theorem ordinary_lp
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          ¬Wins a σ (linear (pairs (C n)) Y)})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) (RowLP.exact_and_rounded a C pop weak he info)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩
  exact ⟨σ,fun h => hbad h.1⟩

end
end RowLP
