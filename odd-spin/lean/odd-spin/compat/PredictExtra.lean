-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ExtraClauses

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

variable {p k L N : ℕ}

omit [Fintype κ] [Nonempty κ] in
lemma predict_extra (R : Population L N) (F : Table κ p) (e : Fin k → κ) :
    predict R (extra F L e) = ∑ i, (tuples R.law (p+1)).expect (fun z =>
      edgeVal L F (e i) (fun l => code (R.src (z l)))) := by
  unfold predict
  simp_rw [apart_extra]
  refine Eq.trans (curry_law R.law (fun z : Fin k → Fin (p+1) → _ =>
    ∑ i, edgeVal L F (e i) (fun l => code (R.src (z i l))))) ?_
  rw [FiniteLaw.expect_fintype_sum]
  exact Finset.sum_congr rfl fun i _ =>
    FiniteLaw.expect_pi_marginal (fun _ => tuples R.law (p+1)) i (fun z => edgeVal L F (e i) (fun l => code (R.src (z l))))

lemma edge_mix (R : Population L N) (F : Table κ p) :
    edge F (mixing R.law R.src) = (tuples R.law (p+1)).expect
      (fun z => meanVal L F (fun l => code (R.src (z l)))) := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  rw [edge_eq F hf]
  exact FiniteLaw.integral_pi_asProbability (fun _ => R.law) (fun _ a => code (R.src a))
    (meanVal L F)

lemma turn_marginal (i : Fin k) (f : κ → ℝ) :
    (turns k).expect (fun z => f (z i)) = coinMean f := by
  unfold turns
  rw [← FiniteLaw.pi_uniform]
  exact (FiniteLaw.expect_pi_marginal (fun _ => (FiniteLaw.uniform : FiniteLaw κ)) i f).trans (coin_mean _)

lemma predict_bonds (R : Population L N) (F : Table κ p) (k : ℕ) :
    (turns k).expect (fun e => predict R (extra F L e)) =
      (k:ℝ) * edge F (mixing R.law R.src) := by
  simp_rw [predict_extra]
  rw [FiniteLaw.expect_fintype_sum,edge_mix]
  refine Eq.trans ?_ (show (∑ _ : Fin k, (tuples R.law (p+1)).expect
    (fun z => meanVal L F (fun l => code (R.src (z l))))) = _ by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteLaw.expect_comm]
  apply FiniteLaw.expect_congr
  intro z
  exact turn_marginal i (fun e => edgeVal L F e (fun l => code (R.src (z l))))

#print axioms predict_bonds
#print axioms predict_old

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
