import Collision

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {κ : Type} [Fintype κ] [Nonempty κ] {p n : ℕ}

def distinctLaw (n p : ℕ) : FiniteLaw (Counts.Bond κ n p) :=
  FiniteLaw.uniform.bind (fun _ =>
    conditional (FiniteLaw.uniform : FiniteLaw (Labels n p)) Function.Injective)

lemma distinct_expect (hn : 0 < n) (f : Counts.Bond κ n p → ℝ)
    {c : ℝ} (hf : ∀ a, |f a - c| ≤ 1) :
    |(distinctLaw n p).expect f - (bondLaw n p).expect f| ≤ 2*((p:ℝ)+1)^2/n := by
  rw [distinctLaw,Counts.bondLaw,FiniteLaw.expect_bind,FiniteLaw.expect_bind,← FiniteLaw.expect_sub]
  apply FiniteLaw.abs_expect_le
  intro e
  refine (conditional_shift _ _ (fun x => f (e,x)) (fun _ => hf _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (collision_prob p hn) (by norm_num)

lemma transfer (hn : 0 < n) (k : ℕ) {G : List (Counts.Bond κ n p) → ℝ}
    (h : BoundedChanges G 1) :
    sampling (distinctLaw n p) k G ≤ sampling (bondLaw n p) k G +
      k*(2*((p:ℝ)+1)^2/n) := by
  induction k generalizing G with
  | zero => simp [sampling]
  | succ k ih =>
    let f := fun a => sampling (bondLaw n p) k (fun xs => G (a::xs))
    let δ := 2*((p:ℝ)+1)^2/n
    have hu : |(distinctLaw n p).expect f - (bondLaw n p).expect f| ≤ δ := by
      apply distinct_expect hn _ (c:=sampling (bondLaw n p) k G)
      intro a
      unfold f
      rw [← samp_sub]
      exact samp_bound _ _ fun xs _ => h [] a xs
    rw [sampling,sampling]
    refine ((distinctLaw n p).expect_mono
      (g:=fun a => f a + k*δ) (fun a => ih (h.head a))).trans ?_
    rw [FiniteLaw.expect_add,FiniteLaw.expect_const,Nat.cast_succ]
    change _ ≤ (bondLaw n p).expect f + ((k:ℝ)+1)*δ
    linarith [(abs_le.mp hu).2]

lemma dist_changes {α : Type} {G : List α → ℝ} (h : Regular G 1) (z : ℝ) :
    BoundedChanges (distance G z) 1 := by
  intro xs a ys
  unfold distance
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact changes h _ _ _

lemma distinct_error (hn : 0 < n) {G : List (Counts.Bond κ n p) → ℝ}
    (h : Regular G 1) (z : ℝ) (d : ℝ≥0) :
    error true d n (distinctLaw n p) G z ≤
      error true d n (bondLaw n p) G z + ((d:ℝ)*2*((p:ℝ)+1)^2)/n := by
  simp only [error,ite_true,← add_div]
  refine div_le_div_of_nonneg_right ((transfer hn _ (dist_changes h _)).trans
    (add_le_add le_rfl ?_)) (by positivity)
  have he : (0:ℝ) < n := by positivity
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ (d:ℝ)*n))
    (show 0 ≤ 2*((p:ℝ)+1)^2/n by positivity)).trans ?_
  field_simp
  nlinarith

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

