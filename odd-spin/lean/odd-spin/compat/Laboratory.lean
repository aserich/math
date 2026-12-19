-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PredictExtra

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

/-!
The physical experiment has a countable statistic recording the disorder.
All averages below are over the original probability space. Finite laws
approximate it *uniformly* over tests, by collapsing the exceptional tail.
-/

structure Experiment (L N : ℕ) where
  Z : Type
  [space : MeasurableSpace Z]
  [inhabited' : Nonempty Z]
  μ : Measure Z
  [prob : IsProbabilityMeasure μ]
  net : Z → Net L N
  record : Z → ℕ
  meas : Measurable record
  same : ∀ z w, record z = record w → net z = net w

attribute [instance] Experiment.space Experiment.prob Experiment.inhabited'

variable {L N : ℕ} (X : Experiment L N)

def Experiment.decode (i : ℕ) := X.net (Function.invFun X.record i)

lemma Experiment.recovers (z : X.Z) : X.decode (X.record z) = X.net z :=
  X.same _ z (Function.invFun_eq ⟨z,rfl⟩)

def Experiment.query {J : Type} [Fintype J] [DecidableEq J] (Q : Question L J) :=
  ∫ z, togetherAvg Q (X.net z) ∂X.μ

def Experiment.scatter (S : PrescribedTree (L+1)) :=
  shapeDeviation X.μ (fun z => (X.net z).α) S (fun z => (X.net z).T)
    (fun z y i => spin ((X.net z).V y i))

lemma Experiment.observable (g : Net L N → ℝ) : Measurable (fun z => g (X.net z)) := by
  simpa only [Function.comp_def,Experiment.recovers] using
    (measurable_of_countable (fun i => g (X.decode i))).comp X.meas

lemma Experiment.integrable (g : Net L N → ℝ) (B : ℝ) (h : ∀ z, |g z| ≤ B) :
    Integrable (fun z => g (X.net z)) X.μ :=
  Integrable.of_bound (X.observable g).aestronglyMeasurable B
    (ae_of_all _ fun _ => by simpa only [Real.norm_eq_abs] using h _)

lemma Experiment.query_bound {J : Type} [Fintype J] [DecidableEq J]
    {Q : Question L J} {B : ℝ} (h : FitsCost Q B) :
    |X.query Q| ≤ B := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => by
    simpa only [Real.norm_eq_abs] using together_bound h _) |>.trans (by simp)

def AccurateFor (R : Population L N) (a : ℕ) (B ε : ℝ) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (_ : Fintype.card I ≤ a)
    (Q : Question L I), FitsCost Q B → |X.query Q - predict R Q| ≤ ε

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
