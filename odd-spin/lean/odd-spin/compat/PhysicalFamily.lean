-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import BulkSwap

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

/-! Embedding the graph with iid signed clauses in the full dictionary. -/

variable {L N p k : ℕ}

def make (F : Table κ p) (r : ℕ → ℝ≥0) : Family where
  Ω _ N := Config N
  tower L N := emptyTower (Config N) (L+1)
  read L _ i y := leaf L y i
  law _ _ _ := Measure.dirac 0
  labels _ N := ((Counts.bondLaw (κ := κ) N p).asProbability storeMark).toMeasure
  rate _ N := r N
  logWeight L N _ k x y := realized (clause (N := max N 1) F) ⟨k,x⟩ (leaf L y)
  measurable L N k y :=
    ((measurable_pi_apply (leaf L y)).comp ((realized_meas (clause (N := max N 1) F)).comp
      (measurable_sigmaMk k))).comp measurable_snd

lemma supported (F : Table κ p) (r : ℕ → ℝ≥0) : Supported (make F r) :=
  fun L N _ => full_read L N

lemma base_sum (F : Table κ p) (r : ℕ → ℝ≥0) (h : RootPath ℝ N) (k : ℕ)
    (x : RootPath ℝ k) (y : FinitePath ((make F r).Ω L N) (L+1)) :
    base (make F r) L N h k x y =
      ∑ i, clause (N := max N 1) F (labels k x i) (leaf L y) :=
  Finset.sum_apply (leaf L y) Finset.univ (fun i => clause (N := max N 1) F (labels k x i))

lemma make_controlled (L N : ℕ) {B : ℝ} {F : Table κ p} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (r : ℕ → ℝ≥0) (d : ℝ≥0) (hr : r N ≤ d*N) :
    Controlled (make F r) L N (B+d) := by
  have hh (a : Mark κ (max N 1) (p+1)) (σ) : |clause F a σ| ≤ B := hf _ _
  have hd := d.coe_nonneg
  refine ⟨by positivity,?_,⟨0,?_⟩,?_,?_,?_⟩
  · have hh' : (r N:ℝ) ≤ (d:ℝ)*N := by exact_mod_cast hr
    exact hh'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro h k x y
    rw [base_sum,zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hh _ _)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro h k j x z y
    rw [base_sum,base_sum,unpack_change,← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · exact (abs_sub _ _).trans ((add_le_add (hh _ _) (hh _ _)).trans (by linarith))
    · intro i _ hi
      rw [Function.update_of_ne hi,sub_self]
  · intro h k z x y
    rw [base_sum,base_sum,Fin.sum_univ_succ]
    simp only [labels,rootArray,Fin.cons_succ,add_sub_cancel_right]
    exact (hh _ _).trans (le_add_of_nonneg_right hd)
  · intro j h z k x y
    rw [base_sum,base_sum,sub_self,abs_zero]
    positivity

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
