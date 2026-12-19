-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import BlockLaw
public import OddLower

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


open Counts OddLower
open scoped ENNReal

variable {p N : ℕ}

lemma atom_pair {X : Type} [MeasurableSpace X] (g : Spin → X) :
    (fair (g true) (g false)).toMeasure = (FiniteLaw.uniform.asProbability g).toMeasure := by
  have hw (i : Spin) :
      (((FiniteLaw.uniform : FiniteLaw Spin).nnWeights.val i):ℝ≥0∞) = (2:ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((Fintype.card Spin : ℝ)⁻¹) = _
    simp [Spin]
  change ((2:ℝ≥0∞)⁻¹ • Measure.dirac (g true) + (2:ℝ≥0∞)⁻¹ • Measure.dirac (g false)) =
    ∑ i, (((FiniteLaw.uniform : FiniteLaw Spin).nnWeights.val i):ℝ≥0∞) • Measure.dirac (g i)
  simp_rw [hw]
  rw [Fintype.sum_bool]

lemma field_zero (N : ℕ) (g : (Fin N → ℝ) → ℝ) :
    (∫ y, g y ∂Measure.pi (fun _ => Measure.dirac (0:ℝ))) = g (fun _ => 0) := by
  have h : ∀ᵐ y ∂Measure.pi (fun _ : Fin N => Measure.dirac (0:ℝ)), ∀ i, y i = 0 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval _ i).ae (p := fun z => z=0) (by simp)
  have he := integral_congr_ae (f := g) (g := fun _ => g (fun _ => 0))
    (h.mono (fun _ h' => congrArg g (funext h')))
  rwa [integral_const,probReal_univ,smul_eq_mul,one_mul] at he

def signedTable (p : ℕ) (β : ℝ) : Table Spin p :=
  fun e => (OddLower.sample (p+1) (if e then β else -β)).1

def indexMean (N : ℕ) {k : ℕ} (a : Fin k → InteractionSample (p+1)) :=
  (∑ i : Fin k → Fin (p+1) → Fin N, logPartition a (fun _ => 0) i) /
    (Fintype.card (Fin k → Fin (p+1) → Fin N):ℝ)

lemma index_pressure (β : ℝ) (N : ℕ) {k : ℕ} (z : Fin k → Spin) :
    indexMean (max N 1) (fun j => OddLower.sample (p+1) (if z j then β else -β)) =
    (FiniteLaw.uniform : FiniteLaw (Fin k → Fin (p+1) → Site N)).expect
      (fun i => pressureList (signedTable p β) (List.ofFn (fun j => (z j,i j)))) +
        ((max N 1:ℕ):ℝ)*Real.log 2 := by
  simp_rw [pressure_list_eq]
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,sub_add_cancel,FiniteLaw.expect_uniform]
  simp [indexMean,logPartition,logWeight,signedTable,Config,Site]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible


