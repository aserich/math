-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Approximation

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

variable {A α β : Type} [Fintype α] [Fintype β]

def marg (G : List A → ℝ) (P : FiniteLaw α) (f : α → A) (xs : List A) :=
  P.expect (fun a => G (f a::xs)-G xs)

def grad (G : List A → ℝ) (P : FiniteLaw α) (f : α → A)
    (Q : FiniteLaw β) (g : β → A) (xs : List A) := marg G Q g xs - marg G P f xs

lemma marg_sym {G : List A → ℝ} (ho : Sym G) (P : FiniteLaw α) (f : α → A) :
    Sym (marg G P f) := by
  intro xs ys h
  unfold marg
  simp_rw [ho h,show ∀ a, G (f a::xs) = G (f a::ys) from fun a => ho (h.cons _)]

lemma grad_sym {G : List A → ℝ} (ho : Sym G) (P : FiniteLaw α) (f : α → A)
    (Q : FiniteLaw β) (g : β → A) : Sym (grad G P f Q g) := by
  intro xs ys h
  rw [grad,grad,marg_sym ho P f h,marg_sym ho Q g h]

lemma grad_lips {G : List A → ℝ} {B : ℝ} (ho : Sym G) (hg : Lips G B)
    (P : FiniteLaw α) (f : α → A) (Q : FiniteLaw β) (g : β → A) :
    Lips (grad G P f Q g) (2*B) := by
  have hh {ι : Type} [Fintype ι] (R : FiniteLaw ι) (h : ι → A) (x : A) (xs : List A) :
      |R.expect (fun a => G (h a::x::xs)) - R.expect (fun a => G (h a::xs))| ≤ B := by
    rw [← R.expect_sub]
    apply FiniteLaw.abs_expect_le
    intro a
    rw [ho (List.Perm.swap x (h a) xs)]
    exact hg _ _
  intro x xs
  simp only [grad,marg,FiniteLaw.expect_sub,FiniteLaw.expect_const,sub_sub_sub_cancel_right]
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub ..).trans (add_le_add (hh _ _ _ _) (hh _ _ _ _))

lemma grad_dir {G : List A → ℝ} (ho : Sym G) (P : FiniteLaw α) (f : α → A)
    (Q : FiniteLaw β) (g : β → A) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1) :
    direction G (optional P f hr hs) (optional Q g hr hs) =
    (fun xs => r * grad G P f Q g xs) := by
  funext xs
  have he (a : A) : G (xs ++ [a]) = G (a::xs) := ho List.perm_append_comm
  simp only [direction,avg_optional,he,grad,marg,FiniteLaw.expect_sub,FiniteLaw.expect_const]
  ring

lemma drop_one (P : FiniteLaw α) (f : α → A) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1)
    (n : ℕ) {G : List A → ℝ} {B : ℝ} (hg : Lips G B) :
    |((optional P f hr hs).rep (n+1)).avg G - ((optional P f hr hs).rep n).avg G| ≤ r*B := by
  let x := optional P f hr hs
  have hd (xs : List A) : |x.avg (fun ys => G (ys++xs)) - G xs| ≤ r*B := by
    rw [avg_optional]
    simp only [List.singleton_append,List.nil_append]
    rw [show r*P.expect (fun a => G (f a::xs))+(1-r)*G xs-G xs =
      r*P.expect (fun a => G (f a::xs)-G xs) by rw [P.expect_sub,P.expect_const]; ring,
        abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (FiniteLaw.abs_expect_le _ fun a => hg _ _) hr.le
  rw [rep,avg_merge,avg_swap,Batch.avg,Batch.avg,← FiniteLaw.expect_sub]
  exact FiniteLaw.abs_expect_le _ fun a => hd _

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
