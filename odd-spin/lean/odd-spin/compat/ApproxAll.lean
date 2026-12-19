-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ApproxScatter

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

variable {L N : ℕ} (X : Experiment L N)

lemma q_approx (k : ℕ) (S : PrescribedTree (L+1)) :
    let m := grid (L+1) 0 (L+1)
    Tendsto (fun n => qExpect m (variation (X.finite n)) k S)
      atTop (𝓝 (qExpect m X.scatter k S)) := by
  induction k generalizing S with
  | zero => exact variation_approx X S
  | succ k ih =>
    simp only [qExpect]
    exact tendsto_finsetSum _ fun v _ => (ih (S.grow v)).const_mul _

lemma error_approx (a K : ℕ) (B : ℝ) :
    Tendsto (fun n => controlError L a B K (variation (X.finite n))) atTop
      (𝓝 (controlError L a B K X.scatter)) :=
  tendsto_const_nhds.add (tendsto_finsetSum _ fun k _ =>
    ((q_approx X k (single _)).const_mul (a:ℝ)).const_mul _)

theorem fit_from_scatter (a K : ℕ) {B ε : ℝ} (hb : 0 ≤ B)
    (h : controlError L a B K X.scatter < ε) :
    ∃ R : Population L N, AccurateFor X R a B ε := by
  have he := ((tail_fades X).const_mul B).add (error_approx X a K B)
  rw [mul_zero,zero_add] at he
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds h)).exists
  refine ⟨X.finite n,?_⟩
  intro I _ _ ha Q hq
  have hu := cost_of_tail X n (together_bound hq)
  exact (abs_sub_le _ (ask (X.finite n) Q) _).trans
    ((add_le_add hu (finite_comparison (X.finite n) hb hq K ha)).trans hn.le)

#print axioms fit_from_scatter

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
