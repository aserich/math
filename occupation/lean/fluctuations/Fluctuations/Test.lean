module
public import Fluctuations.Nonzero
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

variable {μ : Measure Paths} [IsProbabilityMeasure μ]

theorem finite_test (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k)
    (f : (Fin M → ℕ) → ℝ → ℝ) (hf : ∀ i x, |f i x| ≤ 1) (hm : M ≤ L) :
    Integrable (fun ω => f (takeFirst M ω) (part d k h L ω)) μ ∧
    (∫ ω, f (takeFirst M ω) (part d k h L ω) ∂μ) = finiteLaw d k h L f := by
  let g (x : Fin L → ℕ) := f (initial M x) (likelihood d k h L x)
  have he (ω : Paths) : f (takeFirst M ω) (part d k h L ω) = g (takeFirst L ω) := by
    have hh : initial M (takeFirst L ω) = takeFirst M ω := by
      funext i
      rw [initial,dite_eq_left (lt_of_lt_of_le i.isLt hm)]
      rfl
    unfold g
    rw [hh]
    rfl
  simp_rw [he]
  refine finite_sum hμ g ?_
  have hi := independent_total (a:=means d k h L) (fun _ => intensity_nn hd hk _)
  have hn (x : Fin L → ℕ) : 0 ≤ independent (means d k h L) x :=
    prod_nonneg fun _ _ => poisson_nn (intensity_nn hd hk _) _
  exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (hn _) (norm_nonneg _))
    (fun x => mul_le_of_le_one_right (hn x) (by rw [Real.norm_eq_abs];exact hf _ _)) hi.summable

theorem limit_test (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k)
    {W : Paths → ℝ} (hw : Moments μ d k h W)
    (f : (Fin M → ℕ) → ℝ → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    (hl : ∀ i x y, |f i x - f i y| ≤ |x-y|) :
    Tendsto (fun L => finiteLaw d k h L f) atTop
      (𝓝 (∫ ω, f (takeFirst M ω) (W ω) ∂μ)) := by
  let F (i : ℕ) (ω : Paths) := f (takeFirst M ω) (part d k h i ω)
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (F i) μ :=
    (eventually_ge_atTop M).mono fun _ hi => (finite_test hμ hd hk f hf hi).1.1
  have hb : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᵐ ω ∂μ, ‖F i ω‖ ≤ C :=
    ⟨1,Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact hf _ _⟩
  have hh : ∀ᵐ ω ∂μ, Tendsto (fun i => F i ω) atTop (𝓝 (f (takeFirst M ω) (W ω))) := by
    filter_upwards [hw.paths] with ω hx
    refine Metric.tendsto_nhds.mpr fun ε hε =>
      (Metric.tendsto_nhds.mp hx ε hε).mono fun i hi => ?_
    rw [Real.dist_eq] at hi ⊢
    exact (hl _ _ _).trans_lt hi
  exact (tendsto_integral_filter_of_norm_le_const hm hb hh).congr'
    ((eventually_ge_atTop M).mono fun _ hi => (finite_test hμ hd hk f hf hi).2)

end
end Occupy.Product
