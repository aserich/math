-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Thin

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


section
variable {Ω Γ Y : Type}

lemma flip_projects [Fintype Ω] [Fintype Γ] [Fintype Y]
    (l : ℕ) (T : KernelTower Ω l) (U : KernelTower Γ l) (W : KernelTower Y l) :
    KernelTower.Projects (pivot Ω Γ Y) l
      (KernelTower.prod l (KernelTower.prod l T U) W)
      (KernelTower.prod l (KernelTower.prod l T W) U) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_,fun a => ih (T.2 a.1.1) (U.2 a.1.2) (W.2 a.2)⟩
    intro g
    simp only [KernelTower.prod,FiniteLaw.expect_bind]
    apply FiniteLaw.expect_congr
    intro a
    exact FiniteLaw.expect_comm _ _ (fun b c => g ((a,c),b))

lemma flip_paths (l : ℕ) (w : FinitePath ((Ω × Γ) × Y) l) :
    let z := pathMap (pivot Ω Γ Y) l w
    pathFst l (pathFst l z) = pathFst l (pathFst l w) ∧
    pathSnd l z = pathSnd l (pathFst l w) ∧
    pathSnd l (pathFst l z) = pathSnd l w := by
  induction l with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂,Prod.ext rfl h₃⟩
end

omit [Fintype κ] [Nonempty κ] in
lemma feed_swap (S : Point L) (F : Table κ p) (a c : Message κ L p) :
    goesTo (feed (feed S F a) F c) (feed (feed S F c) F a) := by
  refine ⟨pivot _ _ _,flip_projects _ _ _ _,?_⟩
  intro w
  change FinitePath ((S.Ω × Aux a.1) × Aux c.1) (L+1) at w
  obtain ⟨h₁,h₂,h₃⟩ := flip_paths _ w
  dsimp only [feed]
  rw [h₁,h₂,h₃,add_right_comm]
  exact ⟨rfl,rfl⟩

omit [Fintype κ] [Nonempty κ] in
lemma permuted (S : Point L) (F : Table κ p) {xs ys : List (Message κ L p)} (h : xs.Perm ys) :
    value (stack F S xs) = value (stack F S ys) := by
  induction h generalizing S with
  | nil => rfl
  | cons a _ ih => exact ih (feed S F a)
  | swap a c xs => exact ((feed_swap S F c a).stack_same F xs).same
  | trans _ _ ih ih' => exact (ih S).trans (ih' S)

omit [Fintype κ] [Nonempty κ] in
lemma star_perm (F : Table κ p) {xs ys : List (Message κ L p)} (h : xs.Perm ys) :
    star F xs = star F ys := permuted (zeroPoint L) F h

omit [Fintype κ] [Nonempty κ] in
lemma star_empty (F : Table κ p) : star F ([] : List (Message κ L p)) = 0 :=
  backwardLog_const _ (zeroPoint L).T (gridExponents L) (fun i => (gridExponents_pos L i).ne') _

omit [Fintype κ] [Nonempty κ] in
lemma feed_value (S : Point L) (F : Table κ p) {B : ℝ} (hf : ∀ e s, |F e s| ≤ B)
    (a : Message κ L p) : |value (feed S F a)-value S| ≤ B := by
  unfold value
  rw [← backwardLog_prod_fst _ S.T (hidden a.1)]
  apply backwardLog_stability _ _ _ (gridExponents_pos L)
  intro w
  dsimp only [feed]
  rw [add_sub_cancel_left]
  exact pay_bound _ _ (hf _) _ _

omit [Fintype κ] [Nonempty κ] in
lemma stack_end (S : Point L) (F : Table κ p) (a : Message κ L p) (xs : List (Message κ L p)) :
    stack F S (xs ++ [a]) = feed (stack F S xs) F a := by
  induction xs generalizing S with
  | nil => rfl
  | cons b xs ih => exact ih (feed S F b)

omit [Fintype κ] [Nonempty κ] in
lemma star_step (F : Table κ p) {B : ℝ} (hf : ∀ e s, |F e s| ≤ B)
    (a : Message κ L p) (xs : List (Message κ L p)) :
    |star F (a::xs) - star F xs| ≤ B := by
  have hh : (a::xs).Perm (xs ++ [a]) := List.perm_append_comm (l₁ := [a])
  rw [star_perm F hh,star,stack_end]
  exact feed_value _ F hf a

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
