-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import StarQuestion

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

variable {A B C D : Type}

def reshape (z : (A × B) × (C × D)) : (A × C) × (B × D) :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

lemma reshape_proj [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (l : ℕ) (T : KernelTower A l) (U : KernelTower B l)
    (V : KernelTower C l) (W : KernelTower D l) :
    Projects reshape l (KernelTower.prod l (KernelTower.prod l T U) (KernelTower.prod l V W))
      (KernelTower.prod l (KernelTower.prod l T V) (KernelTower.prod l U W)) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_, fun z => ih (T.2 z.1.1) (U.2 z.1.2) (V.2 z.2.1) (W.2 z.2.2)⟩
    intro g
    simp only [KernelTower.prod,FiniteLaw.expect_bind,reshape]
    exact FiniteLaw.expect_congr _ fun _ => FiniteLaw.expect_comm _ _ _

lemma reshape_paths (l : ℕ) (w : FinitePath ((A × B) × (C × D)) l) :
    let z := pathMap reshape l w
    pathFst l (pathFst l z) = pathFst l (pathFst l w) ∧
    pathSnd l (pathFst l z) = pathFst l (pathSnd l w) ∧
    pathFst l (pathSnd l z) = pathSnd l (pathFst l w) ∧
    pathSnd l (pathSnd l z) = pathSnd l (pathSnd l w) := by
  induction l with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂,Prod.ext rfl h₃,Prod.ext rfl h₄⟩

lemma rectangle [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (l : ℕ) (T : KernelTower A l) (U : KernelTower B l)
    (V : KernelTower C l) (W : KernelTower D l)
    (m : Fin l → ℝ) (f : FinitePath A l → FinitePath C l → ℝ)
    (g : FinitePath B l → FinitePath D l → ℝ) :
    backwardLog l (KernelTower.prod l (KernelTower.prod l T U) (KernelTower.prod l V W)) m
      (fun z => f (pathFst l (pathFst l z)) (pathFst l (pathSnd l z)) +
        g (pathSnd l (pathFst l z)) (pathSnd l (pathSnd l z))) =
    backwardLog l (KernelTower.prod l T V) m (fun w => f (pathFst l w) (pathSnd l w)) +
      backwardLog l (KernelTower.prod l U W) m (fun w => g (pathFst l w) (pathSnd l w)) := by
  rw [← backwardLog_prod_add,← backwardLog_of_projects l (reshape_proj l T U V W)]
  congr 1; funext w
  obtain ⟨h₁,h₂,h₃,h₄⟩ := reshape_paths l w
  rw [h₁,h₂,h₃,h₄]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
