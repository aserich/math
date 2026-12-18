module
public import Erasure.Full

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

namespace Statement

/-- A batch has d variables, m checks and k sockets on each side.
    A single uniform permutation matches all nk sockets in n batches. -/
theorem one_pool {d m k : ℕ} [NeZero d] [NeZero k]
    (v : Fin k → Fin d) (w : Fin k → Fin m)
    {ε : Fin d → ℝ} (he : ∀ i, ε i ∈ Set.Icc (0:ℝ) 1) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      (∀ y ∈ Set.Icc (0:ℝ) 1, scalar v w ε y ≤ scalar v w ε x) ∧
      Tendsto (entropyBits v w (transmit he)) atTop (𝓝 (scalar v w ε x)) :=
  erasure v w he

/-- A decoder sees the permutation and every output. Pointwise ambiguity
    gives the exact minima. A single decoder realizes both minima. -/
theorem optimal_errors {d m k n : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    {ε : ℝ} (h : ε ∈ Set.Icc (0:ℝ) 1) :
    (∀ g : Policy n k d, bitError v w h n ≤ symbolLoss v w h g ∧
      blockError v w h n ≤ blockLoss v w h g) ∧
    ∃ g : Policy n k d, bitError v w h n = symbolLoss v w h g ∧
      blockError v w h n = blockLoss v w h g :=
  optimal v w h n

/-- Two degree-three bits and one degree-six check per batch.
    At equality we assert only the zero limiting entropy. -/
theorem regular {ε : ℝ} (h : ε ∈ Set.Icc (0:ℝ) 1) :
    0.4881508841915 < threshold ∧ threshold < 0.4881508841917 ∧
    Tendsto (entropyBits bits36 checks (data h)) atTop (𝓝 (maximum ε)) ∧
    (maximum ε = 0 ↔ ε ≤ threshold) ∧
    (ε < threshold →
      Tendsto (bitError bits36 checks h) atTop (𝓝 0) ∧
      Tendsto (blockError bits36 checks h) atTop (𝓝 0)) ∧
    (threshold < ε →
      IsGreatest {x ∈ Set.Icc (0:ℝ) 1 | x = ε*response x^2} (best ε) ∧
      Tendsto (bitError bits36 checks h) atTop
        (𝓝 (ε * response (best ε)^3 / 2)) ∧
      Tendsto (blockError bits36 checks h) atTop (𝓝 1)) := by
  refine ⟨rate_bracket.1,rate_bracket.2,regular_limit h,⟨?_,below h⟩,
    fun he => ⟨bits_below h he,block_below h he⟩,
    fun he => ⟨largest_root h he,bits_above h he,
      strong_converse _ _ h (size_limit h) (above he)⟩⟩
  exact fun hz => le_of_not_gt fun he => (above he).ne hz.symm

end Statement


end
end OnePool.Erasure
