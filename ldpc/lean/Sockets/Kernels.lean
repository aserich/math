module
public import Sockets.EntropyStatement

@[expose] public section
namespace Sockets.Statement.Typed
open Real MeasureTheory Filter Topology
noncomputable section

variable {Q Y A R X : Type} [Fintype Q] [Fintype X] [DecidableEq Y] [Fintype A] [Fintype R]
  [Nonempty A] [Nonempty R] {k d m : ℕ} (p : Fin d → Prob Q)
  (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)

/-- Channel with ordinary output probabilities. Internally use the uniform
    average over output symbols and scale each likelihood by the alphabet size. -/
def experiment (K : X → Prob R) : Obs X :=
  channel (Selection.Dist.uniform R) fun y x => (Fintype.card R:ℝ) * K x y

omit [Fintype X] in
theorem normalized (K : X → Prob R) (x : X) :
    (∑ y, Selection.Dist.uniform R y * ((Fintype.card R:ℝ) * K x y)) = 1 := by
  have hc : (Fintype.card R:ℝ) ≠ 0 := by positivity
  change (∑ y, (Fintype.card R:ℝ)⁻¹ * ((Fintype.card R:ℝ) * K x y)) = 1
  simp only [inv_mul_cancel_left₀ hc]
  exact (K x).2.2

/-- Local observations U and
    factor observations K are arbitrary stochastic kernels, including zeros. -/
theorem kernels [Nonempty Q] [NeZero d] (U : Fin d → Q → Prob A) (K : Fin m → (Fin k → Q) → Prob R)
    (own : ∀ i x z, (∀ j, w j = i → x j = z j) → K i x = K i z) :
    let L := fun i => experiment (U i)
    let W := fun r => experiment (K r)
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ μ, stationary p v w tag L W t μ ∧
      uncertainty p v w tag L W t μ = C t ∧
      ∀ ν, stationary p v w tag L W t ν → uncertainty p v w tag L W t ν ≤ C t) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto (posterior p v tag L W) atTop (𝓝 (C 1)) := by
  apply conditional_selection p v w tag (fun _ => Selection.Dist.uniform A)
    (fun _ => Selection.Dist.uniform R) (fun i a x => (Fintype.card A:ℝ) * U i x a)
    (fun r y z => (Fintype.card R:ℝ) * K r z y)
  · exact fun i a x => mul_nonneg (by positivity) ((U i x).2.1 a)
  · exact fun i => normalized (U i)
  · exact fun r y z => mul_nonneg (by positivity) ((K r z).2.1 y)
  · exact fun r => normalized (K r)
  intro r y x z h
  rw [own r x z h]

end
end Sockets.Statement.Typed
