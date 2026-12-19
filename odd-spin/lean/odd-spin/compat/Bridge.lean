-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FairModel

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


open Counts

variable {p N : ℕ}

lemma fixed_count (p : ℕ) (d : ℝ≥0) (β : ℝ) (k : ℕ) (hn : 0 < N) :
    (∫ a : Fin k → InteractionSample (p+1),
       indexMean N a ∂Measure.pi (fun _ => (OddLower.model (p+1) d β).disorder.toMeasure)) =
        sampling (bondLaw N p) k (pressureList (signedTable p β)) + (N:ℝ)*Real.log 2 := by
  let g := fun e : Spin => OddLower.sample (p+1) (if e then β else -β)
  have he : (OddLower.model (p+1) d β).disorder.toMeasure = (FiniteLaw.uniform.asProbability g).toMeasure :=
    atom_pair g
  have hh (z : Fin k → Spin) :
      indexMean N (fun j => g (z j)) =
        (FiniteLaw.uniform : FiniteLaw (Fin k → Fin (p+1) → Site N)).expect
          (fun i => pressureList (signedTable p β) (List.ofFn (fun j => (z j,i j)))) +
            (N:ℝ)*Real.log 2 := by
    refine Eq.trans (congrArg (fun n => indexMean n (fun j => g (z j)))
      (max_eq_left (show 1 ≤ N from hn)).symm) ?_
    rw [index_pressure]
    congr 2
    rw [max_eq_left (show 1 ≤ N from hn)]
  simp_rw [he]
  rw [FiniteLaw.integral_pi_asProbability,FiniteLaw.pi_uniform,sampling_bonds]
  simp_rw [hh]
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const]

theorem signed_identity (p : ℕ) (d : ℝ≥0) (β : ℝ) (hn : 0 < N) :
    OAI.DilutedSpinGlass.pressure (OddLower.model (p+1) d β) N =
      Real.log 2 + poissonGraph d (signedTable p β) N / N := by
  let M := OddLower.model (p+1) d β
  let U := fun k => sampling (bondLaw N p) k (pressureList (signedTable p β))
  have hi : Integrable U (poissonMeasure (d*N)) := by
    obtain ⟨B,hb,hf⟩ := finite_bound (signedTable p β)
    exact (pressure_regular N _ hb hf).integrable _ _
  have hx (k : ℕ) (a : Fin k → InteractionSample (p+1)) :
      (∫ y : Fin N → ℝ, ((∑ i : Fin k → Fin (p+1) → Fin N, logPartition a y i) /
        (Fintype.card (Fin k → Fin (p+1) → Fin N) : ℝ))
        ∂Measure.pi (fun _ => M.field.toMeasure)) = indexMean N a := field_zero N _
  unfold OAI.DilutedSpinGlass.pressure
  unfold M at hx
  simp_rw [hx,fixed_count p d β _ hn]
  change (∫ k, U k + (N:ℝ)*Real.log 2 ∂poissonMeasure (d*N)) / (N:ℝ) = _
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul,
    add_div,mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0),add_comm]
  rfl

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
