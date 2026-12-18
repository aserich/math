module
public import Extremes.Optimum

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


namespace Statement
open Selection.Statement

/-- Fair binary signs, two pairs and one group of eleven.
    Both extreme fixed laws lose. The scores are in nats. -/
theorem neither :
    (∀ i, prior i = 1/2) ∧ (∀ x, 0 < rates x) ∧
    (∀ x, rates x = (1 + (499999/500000) * (spin (x 0) * spin (x 1))) *
        (1 + (499999/500000) * (spin (x 2) * spin (x 3))) *
        (1 + (499999/500000) * ∏ j ∈ ({4,5,6,7,8,9,10,11,12,13,14} : Finset (Fin 15)),
          spin (x j))) ∧
    fixed prior rates (1/3) (pureLaw prior) ∧
    uncertainty rates (1/3) (pureLaw prior) < 0.000022 * log 2 ∧
    ∃ ν μ : Law Bool, fixed prior rates (1/3) ν ∧
      Tendsto (fun n : ℕ => nextLaw^[n] reveal) atTop (𝓝 ν) ∧
      uncertainty rates (1/3) ν < 0.011 * log 2 ∧
      fixed prior rates (1/3) μ ∧ 0.01353 * log 2 < uncertainty rates (1/3) μ ∧
      (∀ ξ, fixed prior rates (1/3) ξ → Below (pureLaw prior) ξ ∧ Below ξ ν ∧
        uncertainty rates (1/3) ξ ≤ uncertainty rates (1/3) μ) ∧
      Tendsto (conditional prior rates (1/3)) atTop (𝓝 (uncertainty rates (1/3) μ)) := by
  obtain ⟨hl,lo,sl⟩ := ignorance
  obtain ⟨ν,hν,hf,hi,sh⟩ := informed
  obtain ⟨μ,hm,sm,hmax,hlim⟩ := optimal
  refine ⟨fair,positive,?_,(standard_fixed _).2 hl,by rwa [standard_score],
    ν,μ,(standard_fixed _).2 hf,hν,by rwa [standard_score],hm,sm,?_,hlim⟩
  · intro x
    simp (disch := decide) only [rates,interactionRate,blocks,prod_insert,prod_singleton,
      check,signal,mul_assoc]
  · intro ξ hx
    have hh := (standard_fixed _).1 hx
    exact ⟨lo _ hh,hi _ hh,hmax _ hx⟩

end Statement

end
end Selection.Extremes
