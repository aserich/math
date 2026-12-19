import MaxXOR

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {α : Type} [Fintype α]

open scoped Classical

def indicator (A : α → Prop) (x : α) : ℝ := if A x then 1 else 0

def conditional (P : FiniteLaw α) (A : α → Prop) : FiniteLaw α :=
  if h : 0 < P.expect (indicator A) then
    ⟨fun x => P.weight x*indicator A x / P.expect (indicator A),
      fun x => div_nonneg (mul_nonneg (P.nonneg _) (by unfold indicator; split <;> norm_num)) h.le,
      by rw [← Finset.sum_div]; exact div_self h.ne'⟩
  else P

lemma conditioned (P : FiniteLaw α) (A : α → Prop) (f : α → ℝ)
    (h : 0 < P.expect (indicator A)) :
    P.expect (fun a => indicator A a * f a) =
      P.expect (indicator A) * (conditional P A).expect f := by
  unfold conditional
  rw [dite_eq_left h]
  simp only [FiniteLaw.expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change 0 < ∑ a, P.weight a * indicator A a at h
  field_simp

lemma conditional_shift (P : FiniteLaw α) (A : α → Prop) (f : α → ℝ)
    {c : ℝ} (hf : ∀ a, |f a - c| ≤ 1) :
    |(conditional P A).expect f - P.expect f| ≤ 2*(1-P.expect (indicator A)) := by
  by_cases h : 0 < P.expect (indicator A)
  · let Q := conditional P A
    have hu : |Q.expect f - c| ≤ 1 := by
      rw [← Q.expect_const c,← FiniteLaw.expect_sub]
      exact Q.abs_expect_le hf
    let H := fun a => (1-indicator A a)*(Q.expect f - f a)
    have he : Q.expect f - P.expect f = P.expect H := by
      have hh := conditioned P A f h
      rw [show H = (fun a => ((Q.expect f - f a) - indicator A a * Q.expect f)
          + indicator A a*f a) by funext a; unfold H; ring,
        FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_sub,FiniteLaw.expect_const,
        FiniteLaw.expect_mul_right,hh]
      unfold Q; ring
    rw [he]
    refine (P.abs_expect_le_expect_abs _).trans ?_
    have hb (a) : |H a| ≤ 2*(1-indicator A a) := by
      have ht : 0 ≤ 1-indicator A a := by unfold indicator; split <;> norm_num
      unfold H
      rw [abs_mul,abs_of_nonneg ht,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub_le _ c _).trans (by rw [abs_sub_comm c]; linarith [hf a])) ht
    simpa only [FiniteLaw.expect_mul_left,FiniteLaw.expect_sub,FiniteLaw.expect_const] using
      P.expect_mono hb
  · rw [conditional,dite_eq_right h,sub_self,abs_zero]
    linarith

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
