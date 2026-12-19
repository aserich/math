-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Patterns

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

variable {J : Type} [Fintype J] [DecidableEq J] {L N : ℕ}

def coefficientCore (Q : Question L J) (B : ℝ) {α : Type} [Fintype α]
    (T : KernelTower α (L+1)) (V : FinitePath α (L+1) → J → Spin)
    (S : PrescribedTree (L+1)) :=
  treeMean S (KernelTower.prod _ Q.U T)
    (fun z => normalizedInsertion B (Q.H (pathFst _ z) (V (pathSnd _ z))))

omit [Fintype J] [DecidableEq J] in
lemma coefficient_outside (Q : Question L J) (B : ℝ) {α : Type} [Fintype α]
    (T : KernelTower α (L+1)) (V : FinitePath α (L+1) → J → Spin)
    (S : PrescribedTree (L+1)) :
    coefficientCore Q B T V S =
      (S.sampleLaw T).expect (fun w => reading S Q B (fun j b => V (S.pathAt b w) j)) := by
  rw [coefficientCore,treeMean_eq_expect,sampleExpect_prod,FiniteLaw.expect_comm]
  apply FiniteLaw.expect_congr; intro w
  apply FiniteLaw.expect_congr; intro z
  rw [leafProduct_eq_prod]
  simp only [← pathAt_sampleSnd,← pathAt_sampleFst,sampleSnd_pair,sampleFst_pair]

def actualCoeff (R : Population L N) (Q : Question L J) (B : ℝ) (S : PrescribedTree (L+1)) :=
  R.P.expect (fun a => (FiniteLaw.uniform : FiniteLaw (J → Site N)).expect
    (fun i => coefficientCore Q B (R.net a).T (fun w j => (R.net a).V w (i j)) S))

def modelCoeff (R : Population L N) (Q : Question L J) (B : ℝ) (S : PrescribedTree (L+1)) :=
  (FiniteLaw.pi (fun _ : J => R.law)).expect (fun z =>
    coefficientCore Q B (KernelTower.pi _ (fun j => (R.src (z j)).T))
      (fun w j => (R.src (z j)).V (FinitePath.proj _ w j)) S)

lemma actual_outside (R : Population L N) (Q : Question L J) (B : ℝ) (S : PrescribedTree (L+1)) :
    actualCoeff R Q B S =
    sumOver R S (fun x w => distribution S (empiricalAt S x w) (reading S Q B)) := by
  unfold actualCoeff sumOver
  apply R.P.expect_congr
  intro a
  simp_rw [coefficient_outside]
  rw [FiniteLaw.expect_comm]
  exact FiniteLaw.expect_congr _ fun w => uniforms (history S (R.net a) w) (reading S Q B)

lemma model_outside (R : Population L N) (Q : Question L J) (B : ℝ) (S : PrescribedTree (L+1)) :
    modelCoeff R Q B S = distribution S (meanAt R S) (reading S Q B) := by
  rw [← model_law]
  apply FiniteLaw.expect_congr; intro z
  rw [coefficient_outside]
  exact expect_pi_patterns S (fun j => (R.src (z j)).T) (fun j => (R.src (z j)).V) _

lemma coeff_close (R : Population L N) {Q : Question L J} {B : ℝ} (hb : 0 ≤ B)
    (h : FitsCost Q B) (S : PrescribedTree (L+1)) :
    |actualCoeff R Q B S - modelCoeff R Q B S| ≤ (Fintype.card J:ℝ) * variation R S := by
  rw [actual_outside,model_outside]
  exact empirical_law _ _ _ (reading_bound _ hb h)

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
