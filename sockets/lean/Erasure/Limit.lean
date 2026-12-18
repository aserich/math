module
public import Erasure.Potential

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {ε : Fin d → ℝ} {μ : Belief}
variable [NeZero k]

omit [NeZero k] in
theorem scalar_continuous (v : Fin k → Fin d) (w : Fin k → Fin m)
    (ε : Fin d → ℝ) : Continuous (scalar v w ε) := by
  unfold scalar atBit missed checkCost
  fun_prop

variable [NeZero d]

/-- Every variable-node and check-node degree is allowed, including zero.
    The local erasure probabilities may depend on the bit type. -/
theorem erasure (v : Fin k → Fin d) (w : Fin k → Fin m) (he : ∀ i, ε i ∈ Probability) :
    ∃ x ∈ Probability, (∀ y ∈ Probability, scalar v w ε y ≤ scalar v w ε x) ∧
      Tendsto (entropyBits v w (transmit he)) atTop (𝓝 (scalar v w ε x)) := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (by norm_num : (0:ℝ) ≤ 1)) (scalar_continuous v w ε).continuousOn
  obtain ⟨_,μ,_,_,hm,ht⟩ :=
    OnePool.Statement.bms v w (transmit he) (fun i => bec_sym (he i))
  have hl := scalar_max v w he μ (a := scalar v w ε x) (fun _ hy => h hy)
  have heq := hl.antisymm ((scalar_value v w he hx).symm.trans_le (hm _))
  exact ⟨x,hx,fun _ hy => h hy,by rwa [← heq]⟩


end
end OnePool.Erasure
