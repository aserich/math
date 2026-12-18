module
public import Extremes.Examples
public import Selection.EntropyStatement

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


open Selection.Statement

theorem standard_fixed (μ : Trial Bool) :
    fixed prior rates (1/3) μ ↔ nextLaw μ = μ := by
  obtain ⟨_,hb,h⟩ := finite_cap rates nn
  unfold fixed inbox poisson
  simp only [draws_eq]
  exact fixed_iff h hb (by norm_num : (0:ℝ) ≤ 1/3)

theorem standard_score (μ : Trial Bool) :
    uncertainty rates (1/3) μ = entropyValue rates (1/3) μ := by
  rw [uncertainty,draws_eq,loss_eq nn]
  rfl

theorem optimal :
    ∃ μ, fixed prior rates (1/3) μ ∧
       0.01353 * log 2 < uncertainty rates (1/3) μ ∧
       (∀ ν, fixed prior rates (1/3) ν → uncertainty rates (1/3) ν ≤ uncertainty rates (1/3) μ) ∧
       Tendsto (conditional prior rates (1/3)) atTop (𝓝 (uncertainty rates (1/3) μ)) := by
  obtain ⟨μ,h,hg,ht⟩ := conditional_selection prior rates (1/3) nn (by norm_num)
  refine ⟨μ,h,?_,hg,ht⟩
  obtain ⟨ν,hf,hs⟩ := intermediate
  rw [← standard_score] at hs
  exact lt_of_lt_of_le hs (hg ν ((standard_fixed ν).mpr hf))

end
end Selection.Extremes
