-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import SideBySide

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

variable {A : Type} [Fintype A] {B : Unit → Type} [∀ i,Fintype (B i)]

lemma only_law (P : ∀ i,FiniteLaw (B i)) (g : B () → ℝ) :
    (FiniteLaw.pi P).expect (fun z => g (z ())) = (P ()).expect g := by
  apply Fintype.sum_equiv (Equiv.piUnique B)
  intro z
  change (∏ i,(P i).weight (z i)) * _ = _
  rw [Fintype.prod_unique]
  rfl

def invert (z : A × ((i : Unit) → B i)) := (z.2 (), z.1)

lemma invert_proj (l : ℕ) (T : KernelTower A l) (U : ∀ i, KernelTower (B i) l) :
    Projects invert l (KernelTower.prod l T (KernelTower.pi l U)) (KernelTower.prod l (U ()) T) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_,fun a => ih (T.2 a.1) (fun i => (U i).2 (a.2 i))⟩
    intro g
    simp only [KernelTower.prod,KernelTower.pi,FiniteLaw.expect_bind,invert]
    rw [FiniteLaw.expect_comm]
    exact only_law _ (fun b => T.1.expect (fun a => g (b,a)))

omit [Fintype A] [∀ i,Fintype (B i)] in
lemma invert_paths (l : ℕ) (w : FinitePath (A × ((i : Unit) → B i)) l) :
    let z := pathMap invert l w
    pathFst l z = FinitePath.proj l (pathSnd l w) () ∧ pathSnd l z = pathFst l w := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂⟩

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
