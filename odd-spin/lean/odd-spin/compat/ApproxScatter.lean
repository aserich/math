-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ApproxNet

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

variable {L N : ℕ} (X : Experiment L N) (S : PrescribedTree (L+1))

lemma average_approx {g : ℕ → (x : Net L N) → Paths x S → ℝ}
    {f : (x : Net L N) → Paths x S → ℝ} {B : ℝ} (h : ∀ n z w, |g n z w| ≤ B)
    (ht : ∀ z w, Tendsto (fun n => g n z w) atTop (𝓝 (f z w))) :
    Tendsto (fun n => sumOver (X.finite n) S (g n)) atTop
      (𝓝 (∫ z, (S.sampleLaw (X.net z).T).expect (f (X.net z)) ∂X.μ)) := by
  refine real_approx X (g := fun n x => (S.sampleLaw x.T).expect (g n x))
    (f := fun x => (S.sampleLaw x.T).expect (f x))
    (B := B) (fun n x => FiniteLaw.abs_expect_le _ (h n x)) ?_
  intro x
  exact tendsto_finsetSum _ fun w _ => (ht x w).const_mul _

lemma multi_bound (A : Finset S.Leaf) (x : Net L N) (w : Paths x S) :
    |multi S A x w| ≤ 1 :=
  subsetOverlap_bound S A (fun y i => spin (x.V y i)) (fun _ _ => (abs_spin _).le) w

lemma mad_approx (A : Finset S.Leaf) :
    Tendsto (fun n => mad (X.finite n) S A) atTop
      (𝓝 (subsetDeviation X.μ (fun z => (X.net z).α) S A (fun z => (X.net z).T)
        (fun z y i => spin ((X.net z).V y i)))) := by
  let c := ∫ z, (S.sampleLaw (X.net z).T).expect (multi S A (X.net z)) ∂X.μ
  let a := fun n => sumOver (X.finite n) S (multi S A)
  have hc : Tendsto a atTop (𝓝 c) :=
    average_approx X S (g := fun _ => multi S A) (f := multi S A) (B := 1)
      (fun _ => multi_bound _ _) (fun _ _ => tendsto_const_nhds)
  have ha (n : ℕ) : |a n| ≤ 1 :=
    FiniteLaw.abs_expect_le _ fun _ => FiniteLaw.abs_expect_le _ (multi_bound _ _ _)
  exact average_approx X S (g := fun n x w => |multi S A x w - a n|)
    (f := fun x w => |multi S A x w - c|) (B := 2)
    (fun n x w => by
      rw [abs_abs]
      exact (abs_sub _ _).trans ((add_le_add (multi_bound S A x w) (ha n)).trans (by norm_num)))
    (fun _ _ => (tendsto_const_nhds.sub hc).abs)

lemma variation_approx : Tendsto (fun n => variation (X.finite n) S) atTop (𝓝 (X.scatter S)) := by
  let F := fun A => subsetDeviation X.μ (fun z => (X.net z).α) S A (fun z => (X.net z).T)
    (fun z y i => spin ((X.net z).V y i))
  have he : X.scatter S = ∑ A ∈ Finset.univ.erase ∅, F A := by
    unfold Experiment.scatter shapeDeviation
    rw [← Finset.sum_filter]
    congr 1
    ext A
    simp [Finset.nonempty_iff_ne_empty]
  rw [he]
  exact tendsto_finsetSum _ fun A _ => mad_approx X S A

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
