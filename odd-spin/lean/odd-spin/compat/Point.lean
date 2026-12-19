-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import SiteSplit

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


structure Point (L : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  T : KernelTower Ω (L+1)
  V : FinitePath Ω (L+1) → Spin
  H : FinitePath Ω (L+1) → ℝ

attribute [instance] Point.finite

def zeroPoint (L : ℕ) : Point L where
  Ω := Spin
  T := emptyTower _ (L+1)
  V := leaf L
  H _ := 0

def atSite (U : Strip L N) (i : Site N) : Point L where
  Ω := U.Ω
  T := U.T
  V := U.V
  H := U.H i

abbrev Message (κ : Type) (L p : ℕ) := control L p × κ

abbrev feed (S : Point L) (F : Table κ p) (a : Message κ L p) : Point L where
  Ω := S.Ω × Aux a.1
  T := KernelTower.prod _ S.T (hidden a.1)
  V w := S.V (pathFst _ w)
  H w := S.H (pathFst _ w) + pay a.1 (F a.2) (S.V (pathFst _ w)) (pathSnd _ w)

def value (S : Point L) := backwardLog _ S.T (gridExponents L) S.H

def goesTo (S U : Point L) : Prop :=
  ∃ f : S.Ω → U.Ω, KernelTower.Projects f (L+1) S.T U.T ∧
    ∀ w, U.V (pathMap f _ w) = S.V w ∧ U.H (pathMap f _ w) = S.H w

lemma goesTo.refl (S : Point L) : goesTo S S :=
  ⟨id,KernelTower.Projects.refl _ S.T,fun w => by rw [pathMap_id]; exact ⟨rfl,rfl⟩⟩

lemma goesTo.same {S U : Point L} (h : goesTo S U) : value S = value U := by
  obtain ⟨f,hf,hw⟩ := h
  unfold value
  rw [← backwardLog_of_projects _ hf]
  exact congrArg (backwardLog _ S.T (gridExponents L)) (funext fun w => (hw w).2.symm)

section
variable {Ω Γ Y : Type}

lemma first_map (f : Ω → Γ) (l : ℕ) (y : FinitePath (Ω × Y) l) :
    pathFst l (pathMap (fun x : Ω × Y => (f x.1,x.2)) l y) =
    pathMap f l (pathFst l y) := by
  induction l with
  | zero => rfl
  | succ l ih => exact Prod.ext rfl (ih y.2)

lemma second_map (f : Ω → Γ) (l : ℕ) (y : FinitePath (Ω × Y) l) :
    pathSnd l (pathMap (fun x : Ω × Y => (f x.1,x.2)) l y) = pathSnd l y := by
  induction l with
  | zero => rfl
  | succ l ih => exact Prod.ext rfl (ih y.2)

lemma projects_first [Fintype Ω] [Fintype Y] (l : ℕ) (T : KernelTower Ω l)
    (U : KernelTower Y l) : KernelTower.Projects Prod.fst l (KernelTower.prod l T U) T := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_,fun a => ih (T.2 a.1) (U.2 a.2)⟩
    intro g
    change (T.1.bind (fun _ => U.1)).expect (fun z => g z.1) = _
    rw [FiniteLaw.expect_bind]
    simp only [FiniteLaw.expect_const]
end

omit [Fintype κ] [Nonempty κ] in
lemma goesTo.feed_same {S U : Point L} (h : goesTo S U) (F : Table κ p) (a : Message κ L p) :
    goesTo (feed S F a) (feed U F a) := by
  obtain ⟨f,hf,hw⟩ := h
  refine ⟨fun z => (f z.1,z.2),KernelTower.Projects.prod _ hf
    (KernelTower.Projects.refl _ (hidden a.1)),?_⟩
  intro w
  dsimp only [feed]
  rw [first_map,second_map,(hw _).1,(hw _).2]
  exact ⟨rfl,rfl⟩

def stack (F : Table κ p) : Point L → List (Message κ L p) → Point L
  | S, [] => S
  | S, a::xs => stack F (feed S F a) xs

omit [Fintype κ] [Nonempty κ] in
lemma goesTo.stack_same {S U : Point L} (h : goesTo S U) (F : Table κ p)
    (xs : List (Message κ L p)) : goesTo (stack F S xs) (stack F U xs) := by
  induction xs generalizing S U with
  | nil => exact h
  | cons a xs ih => exact ih (h.feed_same F a)

def star (F : Table κ p) (xs : List (Message κ L p)) := value (stack F (zeroPoint L) xs)

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
