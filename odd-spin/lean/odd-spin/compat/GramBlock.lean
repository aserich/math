-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Fraction

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Fusion

open PartOneProof.Kernel

variable {n : ℕ}

theorem kernel_psd (m : Fin n → ℝ) (hm : Monotone m) (h1 : ∀ i, m i ≤ 1)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) (ht : ∀ i, q ≤ m i) :
    Represented (kernel m q) ∧ ∀ x y, |kernel m q x y| < 1 := by
  induction n generalizing q with
  | zero =>
    have h (x y : Block 0) : |magnet x * magnet y| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (magnet_lt y).le).trans_lt (magnet_lt x)
    refine fraction_rule (Represented.simple magnet) h hq hl _ ?_
    intro x y
    rw [← zero_ratio m,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    unfold kernel; congr 2; ring
  | succ n ih =>
    have hp := hq.trans_le (ht 0)
    have hmon : Monotone (tail m) := fun _ _ h => hm (Fin.succ_le_succ_iff.mpr h)
    obtain ⟨ha,hb⟩ := ih (tail m) hmon (fun i => h1 _) hp (h1 0) (fun _ => hm (Fin.zero_le _))
    exact fraction_rule (K := subkernel m) (gram_mean ha (tilted m) child)
      (fun x y => expect_inside _ (fun a => expect_inside _ (fun b => hb _ _)))
      (div_pos hq hp) ((div_le_one hp).mpr (ht 0)) _ (kernel_step m hp q)

theorem gap_psd (m : Fin (n+1) → ℝ) (hm : Monotone m) (hp : 0 < m 0)
    (h1 : m (Fin.last n) ≤ 1) : Represented (gap m) := by
  obtain ⟨ha,hb⟩ := kernel_psd m hm (fun i => (hm (Fin.le_last i)).trans h1)
    hp ((hm (Fin.le_last _)).trans h1) (fun _ => hm (Fin.zero_le _))
  refine ((ha.log hb).scale (inv_nonneg.mpr hp.le)).congr ?_
  intro x y
  rw [kernel,sub_sub_cancel,Real.log_exp,neg_mul,neg_neg,inv_mul_cancel_left₀ hp.ne']

theorem grid_gap (L : ℕ) : Represented (gap (gridExponents L)) :=
  gap_psd _ (gridExponents_mono L) (gridExponents_pos L 0) (gridExponents_last L).le

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
