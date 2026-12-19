-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Reactions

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

variable {p K L N : ℕ} {B ε : ℝ} {F : Table κ p}
  {X : Experiment L N} {R : Population L N} {d : ℝ≥0}

def addSpin (d : ℝ≥0) (F : Table κ p) (j : Fin (p+1)) (X : Experiment L N) :=
  result X (intensity p d) (plain F L j)

def addEdges (d : ℝ≥0) (F : Table κ p) (X : Experiment L N) :=
  result X (excessRate p d) (batch F L)

def Exchange (d : ℝ≥0) (F : Table κ p) (j : Fin (p+1)) (X : Experiment L N) (ε : ℝ) :=
  ∀ v, |result X (intensity p d) (fresh F j v) - result X (intensity p d) (veteran F j v)| ≤ ε

lemma card_raw (k p : ℕ) : Fintype.card (Inputs k p) ≤ k*(p+1)+1 := by
  simp only [Inputs,Fintype.card_prod,Fintype.card_fin,Nat.mul_add,Nat.mul_one]
  omega

lemma card_old (k p : ℕ) : Fintype.card (Inputs k p ⊕ Unit) ≤ k*(p+1)+1 := by
  simp only [Inputs,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,
    Nat.mul_add,Nat.mul_one]
  omega

lemma card_bonds (k p : ℕ) : Fintype.card (Inputs k (p+1)) ≤ k*(p+1)+1 := by
  simp [Inputs]

lemma field_control (j : Fin (p+1)) (hc : Scope X R p K B ε)
    (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (he : 0 ≤ ε)
    (ht : excess (intensity p d) B K ≤ ε) (hx : Exchange d F j X ε) :
    ∀ v, |first d F (reference R.law j R.src) v - field F (mixing R.law R.src) v| ≤ 5*ε := by
  intro v
  have hn := fit_tests hc hb he ht (Q := fresh F j v) (fun k => card_raw k p)
    (fun _ => changed_fits hf j v)
  have ho := fit_tests hc hb he ht (Q := veteran F j v) (fun k => card_old k p)
    (fun _ => old_fits hf j v)
  rw [model_fresh,abs_le] at hn
  rw [model_old,abs_le] at ho
  have hp := abs_le.mp (hx v)
  rw [abs_le]
  constructor <;> linarith

theorem test_criterion (hr : Reversible F) (hd : 0 < d) (j : Fin (p+1)) (hc : Scope X R p K B ε)
    (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (he : 0 ≤ ε)
    (ht : excess (intensity p d) B K ≤ ε) (hu : excess (excessRate p d) B K ≤ ε)
    (hx : Exchange d F j X ε) :
    upperValue d F L ≤ addSpin d F j X - addEdges d F X + (4+10*(intensity p d:ℝ))*ε := by
  have h₁ := fit_tests hc hb he ht (Q := plain F L j) (fun k => card_raw k p)
    (fun _ => raw_fits hb hf j)
  have h₂ := fit_tests hc hb he hu (Q := batch F L) (fun k => card_bonds k p)
    (fun _ e _ => extra_fits hb hf e)
  simp_rw [ideal_plain,proxy_site] at h₁
  rw [model_batch] at h₂
  have h₃ := stationary_upper hr hd _ _ (field_control j hc hb hf he ht hx)
    (reference_edge R.law R.src F j)
  unfold addSpin addEdges
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

#print axioms test_criterion

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
