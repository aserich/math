-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Outside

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

def polar (L : ℕ) (g : PrescribedTree (L+1) → ℝ) (k : ℕ) :=
  qExpect (grid (L+1) 0 (L+1)) g k (single (L+1))

def powerTail (B : ℝ) (K : ℕ) :=
  ∑' k : ℕ, |insertionRadius B|^(k+K+1)/(k+K+1)

def Expanded (L K : ℕ) (B u : ℝ) (g : PrescribedTree (L+1) → ℝ) : Prop :=
  |(u-B)-∑ k ∈ Finset.range K,(-1:ℝ)^k/(k+1) * polar L g k * insertionRadius B^(k+1)| ≤
    powerTail B K

lemma expanded_avg {α : Type} [Fintype α] {K : ℕ} {B : ℝ}
    (P : FiniteLaw α) (u : α → ℝ) (g : α → PrescribedTree (L+1) → ℝ)
    (h : ∀ a, Expanded L K B (u a) (g a)) :
    Expanded L K B (P.expect u) (fun S => P.expect (fun a => g a S)) := by
  have he := P.abs_expect_le (f := fun a => u a-B-∑ k ∈ Finset.range K,
    (-1:ℝ)^k/(k+1)*polar L (g a) k * insertionRadius B^(k+1)) (B := powerTail B K) h
  simp only [FiniteLaw.expect_sub,FiniteLaw.expect_const,FiniteLaw.expect_finset_sum,
    FiniteLaw.expect_mul_right,FiniteLaw.expect_mul_left,polar,expect_qExpect] at he
  exact he

omit [Fintype J] [DecidableEq J] in
lemma expanded_point {α : Type} [Fintype α] {Q : Question L J} {B : ℝ}
    (hb : 0 ≤ B) (h : FitsCost Q B) (K : ℕ)
    (T : KernelTower α (L+1)) (V : FinitePath α (L+1) → J → Spin) :
    Expanded L K B (observe Q T V) (coefficientCore Q B T V) := by
  have he := normalized_backwardLog_tail (KernelTower.prod _ Q.U T)
    (grid (L+1) 0 (L+1)) (grid_strictMono (by omega)).monotone grid_nonneg
    (fun j => by rw [congr_fun (grid_succ_eq L) j]; exact (gridExponents_pos L j).ne')
    (by simp [grid]) (grid_last (by omega))
    (fun z => Q.H (pathFst _ z) (V (pathSnd _ z))) hb (fun _ => h _ _) K
  rw [grid_succ_eq] at he
  simp only [qMoment,← treeMean_eq_expect] at he
  exact he

lemma expanded_actual (R : Population L N) {Q : Question L J} {B : ℝ}
    (hb : 0 ≤ B) (h : FitsCost Q B) (K : ℕ) :
    Expanded L K B (ask R Q) (actualCoeff R Q B) := by
  unfold ask actualCoeff
  refine expanded_avg R.P _ (fun a S => (FiniteLaw.uniform : FiniteLaw (J → Site N)).expect
    (fun i => coefficientCore Q B (R.net a).T (fun w j => (R.net a).V w (i j)) S)) ?_
  intro a
  exact expanded_avg FiniteLaw.uniform (together Q (R.net a))
    (fun i => coefficientCore Q B (R.net a).T (fun w j => (R.net a).V w (i j)))
    (fun _ => expanded_point hb h _ _ _)

lemma expanded_model (R : Population L N) {Q : Question L J} {B : ℝ}
    (hb : 0 ≤ B) (h : FitsCost Q B) (K : ℕ) :
    Expanded L K B (predict R Q) (modelCoeff R Q B) :=
  expanded_avg (FiniteLaw.pi (fun _ : J => R.law)) (fun z => apart Q (R.src ∘ z))
    (fun z => coefficientCore Q B (KernelTower.pi _ (fun j => (R.src (z j)).T))
      (fun w j => (R.src (z j)).V (FinitePath.proj _ w j))) (fun _ => expanded_point hb h K _ _)

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
