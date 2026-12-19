-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import GramBlock

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Fusion

open PartOneProof.Kernel

variable {p L : ℕ}

section
variable {α β γ : Type}

def assoc (z : (α × β) × γ) : α × (β × γ) := (z.1.1,z.1.2,z.2)

lemma assoc_projects [Fintype α] [Fintype β] [Fintype γ]
    (l : ℕ) (T : KernelTower α l) (U : KernelTower β l) (W : KernelTower γ l) :
    Projects assoc l (KernelTower.prod l (KernelTower.prod l T U) W)
      (KernelTower.prod l T (KernelTower.prod l U W)) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_,fun a => ih (T.2 a.1.1) (U.2 a.1.2) (W.2 a.2)⟩
    intro g
    simp only [KernelTower.prod,FiniteLaw.expect_bind,assoc]

lemma assoc_paths (l : ℕ) (w : FinitePath ((α × β) × γ) l) :
    let z := pathMap assoc l w
    pathFst l z = pathFst l (pathFst l w) ∧
    pathFst l (pathSnd l z) = pathSnd l (pathFst l w) ∧
    pathSnd l (pathSnd l z) = pathSnd l w := by
  induction l with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂,Prod.ext rfl h₃⟩
end

abbrev act (S : Point L) (x : Block (L+1)) : Point L where
  Ω := S.Ω × x.α
  T := KernelTower.prod _ S.T x.T
  V w := S.V (pathFst _ w)
  H w := S.H (pathFst _ w) + x.A (pathSnd _ w) (S.V (pathFst _ w))

lemma act_assoc (S : Point L) (x y : Block (L+1)) :
    goesTo (act (act S x) y) (act S (product x y)) := by
  refine ⟨assoc,assoc_projects _ _ _ _,?_⟩
  intro w
  change FinitePath ((S.Ω × x.α) × y.α) (L+1) at w
  obtain ⟨h₁,h₂,h₃⟩ := assoc_paths _ w
  dsimp only [act,product]
  rw [h₁,h₂,h₃,add_assoc]
  exact ⟨rfl,rfl⟩

lemma act_comm (S : Point L) (x y : Block (L+1)) :
    goesTo (act (act S x) y) (act (act S y) x) := by
  refine ⟨pivot _ _ _,flip_projects _ _ _ _,?_⟩
  intro w
  change FinitePath ((S.Ω × x.α) × y.α) (L+1) at w
  obtain ⟨h₁,h₂,h₃⟩ := flip_paths _ w
  dsimp only [act]
  rw [h₁,h₂,h₃,add_right_comm]
  exact ⟨rfl,rfl⟩

def nilBlock (n : ℕ) : Block n := ⟨Unit,emptyTower Unit n,fun _ _ => 0⟩

lemma act_nil (S : Point L) : value (act S (nilBlock _)) = value S := by
  unfold value
  rw [← backwardLog_prod_fst _ S.T (nilBlock (L+1)).T]
  simp only [act,nilBlock,add_zero]

def atom (F : Table κ p) (a : Message κ L p) : Block (L+1) :=
  ⟨Aux a.1,hidden a.1,fun y s => pay a.1 (F a.2) s y⟩

def bundle (F : Table κ p) : List (Message κ L p) → Block (L+1)
  | [] => nilBlock _
  | a::xs => product (atom F a) (bundle F xs)

omit [Fintype κ] [Nonempty κ] in
lemma act_bundle (F : Table κ p) (xs : List (Message κ L p)) (S : Point L) :
    value (act S (bundle F xs)) = value (stack F S xs) := by
  induction xs generalizing S with
  | nil => exact act_nil _
  | cons a xs ih =>
    rw [bundle,← (act_assoc _ _ _).same,ih]; rfl

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
