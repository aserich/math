module
public import OnePool.Ensemble

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

namespace Statement

/-- A batch has d bits, m parity checks and k sockets on each side.
    v and w specify the incident bit and check, with no restriction
    on either degree list. All copies share a single socket pool.

    Each U i is a finite-output binary memoryless symmetric channel.
    A uniform word of the resulting code is transmitted. Its expected
    conditional entropy per variable, in bits, converges to the
    unrestricted maximum. One symmetric maximizer is a fixed point. -/
theorem bms {d m k : ℕ} [NeZero d] [NeZero k]
    {A : Type} [Fintype A] [Nonempty A] (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A)
    (hs : ∀ i, ∃ σ : Equiv.Perm A, ∀ x y, U i (!x) y = U i x (σ y)) :
    (∀ n (σ : Matching n k), (solutions v w σ).Nonempty) ∧
    ∃ μ : ProbabilityMeasure
        ({p : Bool → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}), SymmetricLaw μ ∧
      (ensemble v w U).step 1 (common k μ) = common k μ ∧
      (∀ ν : ProbabilityMeasure
        ({p : Bool → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}),
        scoreBits v w U ν ≤ scoreBits v w U μ) ∧
      Tendsto (entropyBits v w U) atTop (𝓝 (scoreBits v w U μ)) := by
  obtain ⟨x,hx,he,hu,ht⟩ := code_formula (binary_channels (U := U) v w hs)
  refine ⟨fun _ => feasible v w,x,hx,he,fun ν => ?_,?_⟩
  · change scoreBits v w U (show Belief from ν) ≤ scoreBits v w U x
    rw [score_eq (show Belief from ν),score_eq x]
    exact div_le_div_of_nonneg_right (hu ν) (log_nonneg (by norm_num))
  rw [score_eq,funext (plain_code (v := v) (w := w) (U := U))]
  exact ht.div_const _

end Statement


end
end OnePool
