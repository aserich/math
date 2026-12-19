-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Envelope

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

lemma ratio_step (m : Fin (n+1) → ℝ) (hm : 0 < m 0) (x y : Block (n+1)) :
    Real.exp (-(m 0)*gap m x y) = (tilted m x).expect
      (fun a => (tilted m y).expect (fun b =>
        Real.exp (-(m 0)*gap (tail m) (child x a) (child y b)))) := by
  rw [ratio,score_exp _ hm,score_exp _ hm,score_exp _ hm,tilted,tilted,tilt_pair]
  congr 1
  change (x.T.1.bind (fun _ => y.T.1)).expect _ = _
  erw [FiniteLaw.expect_bind]
  apply FiniteLaw.expect_congr
  intro a
  apply FiniteLaw.expect_congr
  intro b
  rw [ratio]
  change Real.exp (m 0 * score (tail m) (product (child x a) (rev (child y b)))) =
    Real.exp (m 0*score (tail m) (child x a)) * Real.exp (m 0*score (tail m) (child y b)) * _
  rw [mul_div_cancel₀ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne']

def subkernel (m : Fin (n+1) → ℝ) (x y : Block (n+1)) :=
  (tilted m x).expect (fun a => (tilted m y).expect (fun b =>
    kernel (tail m) (m 0) (child x a) (child y b)))

lemma kernel_step (m : Fin (n+1) → ℝ) (hm : 0 < m 0) (q : ℝ) (x y : Block (n+1)) :
    kernel m q x y = 1-(1-subkernel m x y)^(q/m 0) := by
  have he : subkernel m x y = 1 - Real.exp (-(m 0)*gap m x y) := by
    rw [ratio_step m hm]
    simp only [subkernel,kernel,FiniteLaw.expect_sub,FiniteLaw.expect_const]
  rw [he, sub_sub_cancel,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  unfold kernel; congr 2; field_simp

lemma fractional_guard {t q : ℝ} (ht : |t| < 1) (hq : 0 < q) (hl : q ≤ 1) :
    |1-(1-t)^q| < 1 := by
  have h0 : 0 < 1-t := sub_pos.mpr (abs_lt.mp ht).2
  have h1 : (1-t)^q < 2 := lt_of_lt_of_le (Real.rpow_lt_rpow h0.le
    (by linarith [(abs_lt.mp ht).1] : 1-t < 2) hq)
    (Real.rpow_le_self_of_one_le (by norm_num) hl)
  exact abs_lt.mpr ⟨by linarith, by linarith [Real.rpow_pos_of_pos h0 q]⟩

lemma fraction_rule {X : Type*} {K : X → X → ℝ} (h : Represented K)
    (hh : ∀ x y, |K x y| < 1) {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) (F : X → X → ℝ)
    (he : ∀ x y, F x y = 1-(1-K x y)^q) :
    Represented F ∧ ∀ x y, |F x y| < 1 :=
  ⟨(h.fractional hh hq hl).congr (fun x y => (he x y).symm),
    fun x y => by rw [he]; exact fractional_guard (hh x y) hq hl⟩

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
