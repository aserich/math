import SatGame

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {α : Type} [Fintype α] {G : List α → ℝ} {B : ℝ}

lemma sample_center (P : FiniteLaw α) (n : ℕ) (H : List α → ℝ) (c : ℝ) :
    sampling P n (fun xs => (H xs - c)^2) =
      sampling P n (fun xs => (H xs - sampling P n H)^2) + (sampling P n H - c)^2 := by
  let m := sampling P n H
  have he (xs) :
      (H xs - c)^2 = (H xs - m)^2 + (2*(m-c)*(H xs - m) + (m-c)^2) := by ring
  simp_rw [he]
  rw [samp_add,samp_add,samp_mul,samp_sub,samp_const,samp_const]
  unfold m
  rw [sub_self,mul_zero,zero_add]

/-- An elementary variance bound by successive conditioning. -/
lemma sample_variance (P : FiniteLaw α) (n : ℕ) (h : BoundedChanges G B) :
    sampling P n (fun xs => (G xs - sampling P n G)^2) ≤ n*B^2 := by
  induction n generalizing G with
  | zero => simp [sampling]
  | succ n ih =>
    let m := sampling P n G
    have h₀ : sampling P (n+1) (fun xs => (G xs - sampling P (n+1) G)^2) ≤
        sampling P (n+1) (fun xs => (G xs - m)^2) := by
      rw [sample_center P (n+1) G m]
      exact le_add_of_nonneg_right (sq_nonneg _)
    refine h₀.trans ?_
    rw [sampling,← P.expect_const (((n+1:ℕ):ℝ)*B^2)]
    apply P.expect_mono
    intro a
    let H := fun xs => G (a::xs)
    have hu : |sampling P n H - m| ≤ B := by
      unfold m
      rw [← samp_sub]
      exact samp_bound _ _ fun xs _ => h [] a xs
    rw [sample_center P n H m,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (h.head a)) (sq_le_sq.mpr (hu.trans (le_abs_self B)))

lemma sample_dev (P : FiniteLaw α) (n : ℕ) (h : BoundedChanges G 1) :
    sampling P n (fun xs => |G xs - sampling P n G|) ≤ √(n:ℝ) := by
  let H := fun xs => |G xs - sampling P n G|
  have hc := sample_center P n H 0
  have hh : 0 ≤ sampling P n (fun xs => (H xs - sampling P n H)^2) := by
    rw [← samp_const P n 0]
    exact sample_mono P n fun _ => sq_nonneg _
  have hx : sampling P n (fun xs => (H xs-0)^2) ≤ n := by
    simpa only [H, sub_zero, sq_abs, one_pow, mul_one] using sample_variance P n h
  apply Real.le_sqrt_of_sq_le
  rw [hc,sub_zero] at hx
  exact (le_add_of_nonneg_left hh).trans hx

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
