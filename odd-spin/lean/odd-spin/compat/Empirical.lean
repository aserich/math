-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Reindex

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

variable {L N : ℕ} (R : Population L N) (S : PrescribedTree (L+1))

abbrev Paths (x : Net L N) (S : PrescribedTree (L+1)) := Sample x.α S

def history (x : Net L N) (w : Paths x S) (i : Site N) (a : S.Leaf) :=
  x.V (S.pathAt a w) i

def empiricalAt (x : Net L N) (w : Paths x S) := Pattern.empirical (history S x w)

def sumOver (G : (x : Net L N) → Paths x S → ℝ) :=
  R.P.expect (fun a => (S.sampleLaw (R.net a).T).expect (G (R.net a)))

def meanAt (e : S.Leaf → Spin) :=
  sumOver R S (fun x w => empiricalAt S x w e)

def multi (A : Finset S.Leaf) (x : Net L N) (w : Paths x S) :=
  subsetOverlap S A (fun y i => spin (x.V y i)) w

def mad (A : Finset S.Leaf) :=
  sumOver R S (fun x w => |multi S A x w - sumOver R S (multi S A)|)

def variation := ∑ A ∈ Finset.univ.erase ∅, mad R S A

lemma mean_zero (e : S.Leaf → Spin) : 0 ≤ meanAt R S e := by
  unfold meanAt sumOver
  exact R.P.expect_nonneg fun a => FiniteLaw.expect_nonneg _ fun _ => empirical_nonneg _ _

lemma mean_total : (∑ e, meanAt R S e) = 1 := by
  unfold meanAt sumOver empiricalAt
  rw [← FiniteLaw.expect_fintype_sum]
  simp_rw [← FiniteLaw.expect_fintype_sum,empirical_total (show 0 < max N 1 by omega),
    FiniteLaw.expect_const]

lemma at_moment (A : Finset S.Leaf) (x : Net L N) (w : Paths x S) :
    Pattern.moment (empiricalAt S x w) A = multi S A x w := by
  rw [empiricalAt,empirical_moment]
  rfl

lemma mean_moment (A : Finset S.Leaf) :
    Pattern.moment (meanAt R S) A = sumOver R S (multi S A) := by
  unfold sumOver
  rw [show multi (N := N) S A = (fun x w => Pattern.moment (empiricalAt S x w) A) from
    funext fun _ => funext fun _ => (at_moment _ _ _ _).symm]
  unfold Pattern.moment
  simp only [FiniteLaw.expect_fintype_sum,FiniteLaw.expect_mul_right]
  rfl

lemma mean_mass (e : S.Leaf → Spin) :
    R.law.expect (fun a => patternMass S (R.src a).T (R.src a).V e) = meanAt R S e := by
  unfold Population.law meanAt sumOver
  rw [FiniteLaw.expect_bind]
  apply FiniteLaw.expect_congr
  intro a
  simp_rw [empiricalAt,empirical_eq_uniform]
  rw [FiniteLaw.expect_comm]
  rfl

lemma sum_abs {G H : (x : Net L N) → Paths x S → ℝ}
    (h : ∀ x w, |G x w| ≤ H x w) :
    |sumOver R S G| ≤ sumOver R S H := by
  rw [abs_le]
  unfold sumOver
  constructor
  · rw [← FiniteLaw.expect_neg]
    apply FiniteLaw.expect_mono; intro a
    rw [← FiniteLaw.expect_neg]
    exact FiniteLaw.expect_mono _ fun w => (abs_le.mp (h _ _)).1
  · exact FiniteLaw.expect_mono _ fun _ => FiniteLaw.expect_mono _ fun _ => (abs_le.mp (h _ _)).2

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
