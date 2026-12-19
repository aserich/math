-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Columns

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {A B C I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {p k : ℕ}

lemma curry_law [Fintype A] (P : FiniteLaw A) (f : (I → J → A) → ℝ) :
    (FiniteLaw.pi (fun _ : I × J => P)).expect (fun z => f (fun i j => z (i,j))) =
    (FiniteLaw.pi (fun _ : I => FiniteLaw.pi (fun _ : J => P))).expect f := by
  apply Fintype.sum_equiv (Equiv.curry I J A)
  intro z
  change (∏ h, P.weight (z h)) * _ = _
  rw [Fintype.prod_prod_type]; rfl

lemma uniform_curry [Fintype A] [Nonempty A] (f : (I → J → A) → ℝ) :
    (FiniteLaw.uniform : FiniteLaw (I × J → A)).expect (fun z => f (fun i j => z (i,j))) =
    FiniteLaw.uniform.expect f := by
  simpa only [FiniteLaw.pi_uniform] using curry_law FiniteLaw.uniform f

abbrev Inputs (k p : ℕ) := Fin k × Fin p
def cut (k p : ℕ) : Fin p ⊕ Inputs k p ≃ Inputs (k+1) p where
  toFun := Sum.elim (fun l => (0,l)) (fun v => (v.1.succ,v.2))
  invFun v := Fin.cases (.inl v.2) (fun i => .inr (i,v.2)) v.1
  left_inv v := by
    rcases v with l|⟨i,l⟩ <;> simp
  right_inv v := by
    rcases v with ⟨i,l⟩
    cases i using Fin.cases <;> simp

lemma refl_proj [Fintype A] (n : ℕ) (T : KernelTower A n) : Projects id n T T := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => rfl,fun x => ih (T.2 x)⟩

lemma right_paths (π : B → C) (l : ℕ) (w : FinitePath (A × B) l) :
    let z := pathMap (fun x : A × B => (id x.1,π x.2)) l w
    pathFst l z = pathFst l w ∧ pathSnd l z = pathMap π l (pathSnd l w) := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂⟩

lemma split_rhs [Fintype A] [Fintype B] [Fintype C]
    {l : ℕ} (T : KernelTower A l) {U : KernelTower B l} {W : KernelTower C l}
    {π : B → C} (h : Projects π l U W)
    (m : Fin l → ℝ)
    (f : FinitePath A l → FinitePath B l → ℝ) (g : FinitePath A l → FinitePath C l → ℝ)
    (hf : ∀ a b, f a b = g a (pathMap π l b)) :
    backwardLog l (KernelTower.prod l T U) m (fun w => f (pathFst _ w) (pathSnd _ w)) =
    backwardLog l (KernelTower.prod l T W) m (fun w => g (pathFst _ w) (pathSnd _ w)) := by
  rw [← backwardLog_of_projects l (Projects.prod l (refl_proj _ T) h)]
  congr 1; funext w
  obtain ⟨h₁,h₂⟩ := right_paths π l w
  rw [h₁,h₂,hf]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
