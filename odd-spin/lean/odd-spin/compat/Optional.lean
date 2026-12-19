-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Halving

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

open Batch Counts

variable {A α β : Type} [Fintype α] {r : ℝ}

def optional (P : FiniteLaw α) (f : α → A) (hr : 0 < r) (hs : r ≤ 1) : Batch A :=
  ⟨Bool × α,(toss r hr hs).bind (fun _ => P),fun z => if z.1 then [f z.2] else []⟩

lemma avg_optional (P : FiniteLaw α) (f : α → A) (hr : 0 < r) (hs : r ≤ 1) (G : List A → ℝ) :
    (optional P f hr hs).avg G = r*P.expect (fun a => G [f a]) + (1-r)*G [] := by
  change ((toss r hr hs).bind (fun _ => P)).expect (fun z => G (if z.1 then [f z.2] else [])) = _
  simp only [FiniteLaw.expect_bind,toss_mean,ite_true,Bool.false_eq_true,ite_false,
    FiniteLaw.expect_const]

lemma retain_sampler (P : FiniteLaw α) (f : α → A) (hr : 0 < r) (hs : r ≤ 1)
    (G : List A → ℝ) (xs : List β) :
    ((optional P f hr hs).rep xs.length).avg G =
      retain r xs (fun ys => sampling P ys.length (fun zs => G (zs.map f))) := by
  induction xs generalizing G with
  | nil => exact avg_empty _
  | cons b xs ih =>
    rw [List.length_cons,rep,avg_merge,avg_swap,retain]
    simp_rw [avg_optional,List.singleton_append,List.nil_append]
    rw [ih]
    congr 1; funext ys
    rw [List.length_cons,sampling,samp_add,samp_mul,samp_mul]
    congr 2
    rw [sampling_pi,FiniteLaw.expect_comm]
    simp_rw [sampling_pi,List.map_cons]

lemma samp_one (P : FiniteLaw α) (H : List α → ℝ) {B : ℝ} (h : Regular H B) (k : ℕ) :
    |sampling P (k+1) H - sampling P k H| ≤ B := by
  simpa only [Nat.cast_succ,add_sub_cancel_left,add_sub_cancel_right,
    abs_one,mul_one] using h.lip_samp P (k+1) k

lemma lift_regular (P : FiniteLaw α) (H : List α → ℝ) {B : ℝ} (h : Regular H B) :
    Regular (fun xs : List β => sampling P xs.length H) B := by
  refine ⟨h.pos,?_,fun a xs => samp_one P H h _,h.zero⟩
  intro xs ys hp
  rw [hp.length_eq]

lemma sampler_value (P : FiniteLaw α) (f : α → A) (hr : 0 < r) (hs : r ≤ 1)
    (G : List A → ℝ) (n : ℕ) :
    ((optional P f hr hs).rep n).avg G =
      retain r (List.finRange n) (fun ys => sampling P ys.length (fun zs => G (zs.map f))) := by
  rw [← retain_sampler P f hr hs G (List.finRange n),List.length_finRange]

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
