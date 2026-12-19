-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Costs

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p k L N : ℕ} {B ε : ℝ} {F : Table κ p}
  {I : ℕ → Type} [∀ k,Fintype (I k)] [∀ k,DecidableEq (I k)]

abbrev Tests (κ : Type) (I : ℕ → Type) (L : ℕ) :=
  (k : ℕ) → (Fin k → κ) → κ → Question L (I k)

def actual (X : Experiment L N) (Q : Tests κ I L) (k : ℕ) :=
  coinMean (fun c => (turns k).expect (fun e => X.query (Q k e c)))

def ideal (R : Population L N) (Q : Tests κ I L) (k : ℕ) :=
  coinMean (fun c => (turns k).expect (fun e => predict R (Q k e c)))

def result (X : Experiment L N) (r : ℝ≥0) (Q : Tests κ I L) :=
  ∫ k, actual X Q k ∂poissonMeasure r

lemma joint_bound {Q : Tests κ I L} (hq : ∀ k e c, FitsCost (Q k e c) (B + B*k))
    (X : Experiment L N) (k : ℕ) : |actual X Q k| ≤ B + B*k := by
  rw [actual,← coin_mean]
  exact FiniteLaw.abs_expect_le _ fun _ => FiniteLaw.abs_expect_le _ fun _ => X.query_bound (hq _ _ _)

lemma model_bound {Q : Tests κ I L} (hq : ∀ k e c, FitsCost (Q k e c) (B + B*k))
    (R : Population L N) (k : ℕ) : |ideal R Q k| ≤ B + B*k := by
  rw [ideal,← coin_mean]
  exact FiniteLaw.abs_expect_le _ fun _ => FiniteLaw.abs_expect_le _ fun _ => predict_bound (hq _ _ _) _

def Scope (X : Experiment L N) (R : Population L N) (p K : ℕ) (B ε : ℝ) :=
  AccurateFor X R (K*(p+1)+1) (B + B*K) ε

lemma fit_tests {X : Experiment L N} {R : Population L N} {K : ℕ}
    (h : Scope X R p K B ε) (hb : 0 ≤ B) (he : 0 ≤ ε)
    {r : ℝ≥0} (ht : excess r B K ≤ ε) {Q : Tests κ I L}
    (hi : ∀ k, Fintype.card (I k) ≤ k*(p+1)+1)
    (hq : ∀ k e c, FitsCost (Q k e c) (B + B*k)) :
    |result X r Q - ∫ k, ideal R Q k ∂poissonMeasure r| ≤ 2*ε := by
  apply tail_comparison r hb he ht (joint_bound hq X) (model_bound hq R)
  intro k hk
  have hc := (hi k).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)
  rw [actual,ideal,← coin_mean,← coin_mean,← FiniteLaw.expect_sub]
  apply FiniteLaw.abs_expect_le; intro c
  rw [← FiniteLaw.expect_sub]
  refine FiniteLaw.abs_expect_le _ fun e => h hc (Q k e c) ?_
  intro y s
  exact (hq k e c y s).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hb))

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
