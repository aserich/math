-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import MeanTest

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p N L k : ℕ} [NeZero N] {I : ℕ → Type} [∀ k,Fintype (I k)] [∀ k,DecidableEq (I k)]

def localValue (D : Decor L N) (E : Energy N) (Q : Tests κ I L) (k : ℕ) :=
  FiniteLaw.uniform.expect (fun c =>
    (turns k).expect (fun e =>
      FiniteLaw.uniform.expect (fun i => D.combined E (Q k e c) i)))

def localGain (D : Decor L N) (E : Energy N) (r : ℝ≥0) (Q : Tests κ I L) :=
  (∫ k, localValue D E Q k ∂poissonMeasure r) - D.free E

lemma plain_value (D : Decor L N) (E : Energy N) (F : Table κ p) (j : Fin (p+1))
    (k : ℕ) :
    localValue D E (Cavity.plain F L j) k =
      (turns k).expect (fun e => FiniteLaw.uniform.expect (fun i =>
        D.lift.free (liftOldEnergy E + incident F j e i))) := by
  simp only [localValue,combined_raw,FiniteLaw.expect_const]

lemma batch_value (D : Decor L N) (E : Energy N) (F : Table κ p) (k : ℕ) :
    localValue D E (batch F L) k =
      (turns k).expect (fun e => FiniteLaw.uniform.expect (fun i =>
        D.free (E + separate F e i))) := by
  simp only [localValue,combined_batch,FiniteLaw.expect_const]

lemma fresh_value (D : Decor L N) (E : Energy N) (F : Table κ p) (j : Fin (p+1))
    (v : control L p) (k : ℕ) :
    localValue D E (Cavity.fresh F j v) k =
      (turns k).expect (fun e => FiniteLaw.uniform.expect (fun i =>
        probeAt D.lift F v 0 (liftOldEnergy E + incident F j e i))) := by
  simp only [localValue,combined_fresh,probeAt]
  rw [FiniteLaw.expect_comm]
  exact FiniteLaw.expect_congr _ fun _ => FiniteLaw.expect_comm _ _ _

lemma old_value (D : Decor L N) (E : Energy N) (F : Table κ p) (j : Fin (p+1))
    (v : control L p) (k : ℕ) :
    localValue D E (veteran F j v) k =
      (turns k).expect (fun e => FiniteLaw.uniform.expect (fun i =>
        commonAt D.lift F v (liftOldEnergy E + incident F j e i))) := by
  simp only [localValue,combined_old,commonAt,probeAt]
  rw [FiniteLaw.expect_comm]
  refine FiniteLaw.expect_congr _ fun e => ?_
  rw [FiniteLaw.expect_comm]
  refine Eq.trans (singleton_split (fun i (t : Fin N) =>
    FiniteLaw.uniform.expect (fun c =>
      D.lift.tested (atom F (v,c)) t.succ (liftOldEnergy E + incident F j e i)))) ?_
  rfl

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
