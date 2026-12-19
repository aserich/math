-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Empirical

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

open Pattern

variable {J : Type} [Fintype J] [DecidableEq J] {L N : ℕ}
    (R : Population L N) (S : PrescribedTree (L+1))

def distribution (P : (S.Leaf → Spin) → ℝ) (g : (J → S.Leaf → Spin) → ℝ) :=
  ∑ e, (∏ j, P (e j))*g e

lemma empirical_law (g : (J → S.Leaf → Spin) → ℝ) (hg : ∀ a, |g a| ≤ 1) :
    |sumOver R S (fun x w => distribution S (empiricalAt S x w) g) -
      distribution S (meanAt R S) g| ≤ (Fintype.card J:ℝ) * variation R S := by
  let G := fun (x : Net L N) w => distribution S (empiricalAt S x w) g - distribution S (meanAt R S) g
  let H := fun (x : Net L N) w => (Fintype.card J:ℝ) * ∑ A ∈ Finset.univ.erase ∅,
    |multi S A x w-sumOver R S (multi S A)|
  have h (x w) : |G x w| ≤ H x w := by
    have hh := many_patterns (empiricalAt S x w) (meanAt R S) (empirical_nonneg (history S x w))
      (mean_zero R S) (empirical_total (show 0 < max N 1 by omega) (history S x w)) (mean_total R S) g hg
    simp_rw [at_moment,mean_moment] at hh
    exact hh
  have he := sum_abs R S h
  simp only [G,H,sumOver,FiniteLaw.expect_sub,FiniteLaw.expect_const,FiniteLaw.expect_mul_left,
    FiniteLaw.expect_finset_sum] at he
  exact he

lemma model_law (g : (J → S.Leaf → Spin) → ℝ) :
    (FiniteLaw.pi (fun _ : J => R.law)).expect (fun z =>
      ∑ e, (∏ j, patternMass S (R.src (z j)).T (R.src (z j)).V (e j))*g e) =
      distribution S (meanAt R S) g := by
  rw [FiniteLaw.expect_fintype_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [FiniteLaw.expect_mul_right,FiniteLaw.expect_pi_product (fun _ : J => R.law)
    (fun j a => patternMass S (R.src a).T (R.src a).V (e j))]
  simp only [mean_mass]

def reading (Q : Question L J) (B : ℝ) (e : J → S.Leaf → Spin) :=
  (S.sampleLaw Q.U).expect (fun w => ∏ b, normalizedInsertion B
    (Q.H (S.pathAt b w) (fun j => e j b)))

omit [Fintype J] [DecidableEq J] in
lemma reading_bound {Q : Question L J} {B : ℝ} (hb : 0 ≤ B) (h : FitsCost Q B)
    (e : J → S.Leaf → Spin) : |reading S Q B e| ≤ 1 := by
  apply FiniteLaw.abs_expect_le
  intro w
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => normalizedInsertion_bound hb (h _ _))

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
