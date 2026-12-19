module
public import Fluctuations.Test

@[expose] public section
namespace Occupy.Statement
open Real Finset Filter Topology MeasureTheory Occupy.Product
open scoped Classical
noncomputable section

/-- On one probability space the count coordinates have independent Poisson
laws, starting at length h+1. The finite likelihoods converge a.s. and in
mean square. The same positive random variable describes the joint limit
of the normalized solution count and any fixed number of remaining cycles. -/
theorem infinite_product (r s d h : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (hd : 2 ≤ d) (sub : (d:ℝ) < cutoff r s) :
    (large r s d).NeBot ∧
    ∃ μ : Measure (ℕ → ℕ), IsProbabilityMeasure μ ∧
      (∀ L x, μ.real {ω | takeFirst L ω = x} = independent (means d (r+s) h L) x) ∧
      ∃ W : (ℕ → ℕ) → ℝ, Measurable W ∧ MemLp W 2 μ ∧
        (∀ᵐ ω ∂μ, 0 < W ω ∧ Tendsto (fun L => part d (r+s) h L ω) atTop (𝓝 (W ω))) ∧
        Tendsto (fun L => ∫ ω, (part d (r+s) h L ω - W ω)^2 ∂μ) atTop (𝓝 0) ∧
        (∫ ω, W ω ∂μ) = 1 ∧ (∫ ω, W ω^2 ∂μ) = envelope d (r+s) h ∧
        ∀ (M : ℕ) (f : (Fin M → ℕ) → ℝ → ℝ), (∀ i x, |f i x| ≤ 1) →
          (∀ i x y, |f i x - f i y| ≤ |x-y|) →
          Tendsto (fun L => finiteLaw d (r+s) h L f) atTop
            (𝓝 (∫ ω, f (takeFirst M ω) (W ω) ∂μ)) ∧
          Tendsto (jointLaw h f) (large r s d) (𝓝 (∫ ω, f (takeFirst M ω) (W ω) ∂μ)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  obtain ⟨μ,hp,hμ⟩ := exists_process hd hk h
  obtain ⟨W,hw⟩ := limit_product P sub hμ
  refine ⟨large_nonempty P.hd,μ,hp,hμ,W,hw.measurable,hw.square,
    (positive P sub hμ hw).and hw.paths,hw.quadratic,hw.mean,hw.second,?_⟩
  intro M f hf hl
  have ht := limit_test hμ hd hk hw f hf hl
  obtain ⟨z,hz,hg⟩ := joint_limit P sub h f hf hl
  rw [tendsto_nhds_unique hz ht] at hg
  exact ⟨ht,hg⟩

end
end Occupy.Statement
