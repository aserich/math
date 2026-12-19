-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ProbeRow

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

variable {p l L N : ℕ}

def hits (t : Fin l → Fin N) (i : Fin N) : ℝ := ∑ d, if t d = i then 1 else 0

lemma swap_row (u : Kind L → ℝ) (a : Fin l → Kind L) (t : Fin l → Fin N)
    (i : Fin N) (y σ) :
    |(row u a t).lift.H y σ - (row u a t).lift.H y (sidestep (Equiv.swap i.succ 0) σ)| ≤
      2 * hits t i := by
  dsimp only [Decor.lift,row,hits]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  by_cases hd : t d = i
  · rw [ite_eq_left hd,mul_one]
    exact (abs_sub _ _).trans ((add_le_add (log_le _ _ _ _) (log_le _ _ _ _)).trans (by norm_num))
  · have hh : sidestep (Equiv.swap i.succ 0) σ (t d).succ = σ (t d).succ :=
      congrArg σ (Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_injective _ |>.ne hd) (Fin.succ_ne_zero _))
    rw [hh,ite_eq_right hd,sub_self,abs_zero,mul_zero]

lemma mean_hits [NeZero N] (t : Fin l → Fin N) :
    FiniteLaw.uniform.expect (hits t) = (l:ℝ) / N := by
  rw [FiniteLaw.expect_uniform,Fintype.card_fin]
  unfold hits
  rw [Finset.sum_comm]
  simp

lemma exchange_row [NeZero N] (u : Kind L → ℝ) (a : Fin l → Kind L) (t : Fin l → Fin N)
    (F : Table κ p) (v : control L p) (d : ℝ≥0) :
    |probed (row u a t).lift F v d 0 -
      FiniteLaw.uniform.expect (fun i : Fin N => probed (row u a t).lift F v d i.succ)| ≤
      2 * ((l:ℝ)/N) := by
  let D := (row u a t).lift
  have hh (i : Fin N) : |probed D F v d 0 - probed D F v d i.succ| ≤ 2*hits t i := by
    have hg := probed_swap (Equiv.swap i.succ 0) F v d i.succ (swap_row u a t i)
    rw [Equiv.swap_apply_left] at hg
    exact hg
  rw [← mean_hits t,← FiniteLaw.expect_mul_left,← (FiniteLaw.uniform : FiniteLaw (Fin N)).expect_const
    (probed (row u a t).lift F v d 0),← FiniteLaw.expect_sub]
  rw [abs_le]
  constructor
  · rw [← FiniteLaw.expect_neg]
    exact FiniteLaw.expect_mono _ fun i => (abs_le.mp (hh i)).1
  · exact FiniteLaw.expect_mono _ fun i => (abs_le.mp (hh i)).2

theorem gain_row [NeZero N] (u : Kind L → ℝ) (a : Fin l → Kind L) (t : Fin l → Fin N)
    {F : Table κ p} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F)
    (v : control L p) (j : Fin (p+1)) (d : ℝ≥0) :
    |newGain d F (row u a t) j v - oldGain d F (row u a t) j v| ≤
      2 * ((l:ℝ)/N) + 2 * newError B d p N := by
  have h₁ := exchange_row u a t F v d
  have h₂ := conditional_exchange hb hf hs d (row u a t) j v
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

#print axioms gain_row

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
