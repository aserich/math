-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PoissonBudget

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

variable {p k L N : ℕ} {B : ℝ} {F : Table κ p}

def Raw (F : Table κ p) (L : ℕ) (j : Fin (p+1)) (e : Fin k → κ) (_ : κ) :=
  starTest F j e (zeroPoint L)

def changed (F : Table κ p) (j : Fin (p+1)) (v : control L p) (e : Fin k → κ) (c : κ) :=
  starTest F j e (feed (zeroPoint L) F (v,c))

omit [Fintype κ] [Nonempty κ] in
lemma raw_bound (hf : ∀ e s, |F e s| ≤ B) (j : Fin (p+1)) (e : Fin k → κ)
    (y : FinitePath (zeroPoint L).Ω (L+1)) (s : Inputs k p → Spin) :
    |(starTest F j e (zeroPoint L)).H y s| ≤ B*k := by
  simp only [starTest,zeroPoint,zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hf _ _)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

omit [Fintype κ] [Nonempty κ] in
lemma raw_fits (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (j : Fin (p+1)) (e : Fin k → κ)
    (c : κ) : FitsCost (Raw F L j e c) (B + B*k) :=
  fun _ _ => (raw_bound hf j e _ _).trans (le_add_of_nonneg_left hb)

omit [Fintype κ] [Nonempty κ] in
lemma changed_fits (hf : ∀ e s, |F e s| ≤ B) (j : Fin (p+1)) (v : control L p)
    (e : Fin k → κ) (c : κ) : FitsCost (changed F j v e c) (B + B*k) := by
  intro y s
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · change |0 + pay v (F c) _ _| ≤ B
    rw [zero_add]
    exact pay_bound _ _ (hf _) _ _
  · have hh := raw_bound hf j e (pathFst _ y) s
    simp only [starTest,zeroPoint,zero_add] at hh
    exact hh

omit [Fintype κ] [Nonempty κ] in
lemma old_fits (hf : ∀ e s, |F e s| ≤ B) (j : Fin (p+1)) (v : control L p)
    (e : Fin k → κ) (c : κ) : FitsCost (oldTest F j v e c) (B + B*k) := by
  intro y s
  rw [add_comm]
  exact (abs_add_le _ _).trans (add_le_add (raw_bound hf j e _ _) (pay_bound _ _ (hf _) _ _))

omit [Fintype κ] [Nonempty κ] in
lemma extra_fits (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (e : Fin k → κ) :
    FitsCost (extra F L e) (B + B*k) := by
  intro y s
  dsimp only [extra]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hf _ _)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  exact le_add_of_nonneg_left hb

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
