-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LiftSpace

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {A B : Type} {L N : ℕ}

def transfer (w : (Spins (N+1) × A) × B) : (Spins N × A) × (Spin × B) :=
  ((fun i => w.1.1 i.succ,w.1.2),w.1.1 0,w.2)

lemma transfer_proj [Fintype A] [Fintype B] (l N : ℕ)
    (U : KernelTower A l) (T : KernelTower B l) :
    Projects transfer l (KernelTower.prod l (KernelTower.prod l (emptyTower (Spins (N+1)) l) U) T)
      (KernelTower.prod l (KernelTower.prod l (emptyTower (Spins N) l) U)
        (KernelTower.prod l (emptyTower Spin l) T)) :=
  Projects.comp l (Projects.prod l (detach_proj _ _ U) (refl_proj l T)) (assoc_projects _ _ _ _)

lemma transfer_paths (l : ℕ) (w : FinitePath ((Spins (N+1) × A) × B) l) :
    let z := pathMap transfer l w
    pathFst l (pathFst l z) = pathMap (fun x : Spins (N+1) => fun i => x i.succ) l (pathFst l (pathFst l w)) ∧
    pathFst l (pathSnd l z) = pathMap (fun x : Spins (N+1) => x 0) l (pathFst l (pathFst l w)) ∧
    pathSnd l (pathFst l z) = pathSnd l (pathFst l w) ∧
    pathSnd l (pathSnd l z) = pathSnd l w := by
  induction l with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂,Prod.ext rfl h₃,Prod.ext rfl h₄⟩

namespace Decor

lemma lift_free (D : Decor L N) (E : Energy N) {I : Type} (Q : Question L I)
    (i : I → Fin N) (G : Energy (N+1))
    (a : Spin → Q.β)
    (ht : Projects a (L+1) (emptyTower Spin (L+1)) Q.U)
    (hq : ∀ (σ : Spins (N+1)) y,
      leaf L y = σ 0 → Q.H (pathMap a _ y) (fun d => σ (i d).succ) = G σ) :
    D.combined E Q i = D.lift.free (liftOldEnergy E + G) := by
  have hp := Projects.comp _ (detach_proj (L+1) N D.U)
    (Projects.prod _ (refl_proj _ D.tower) ht)
  unfold combined
  rw [← backwardLog_of_projects _ hp]
  unfold free
  congr 1; funext w
  rw [pathMap_comp]
  obtain ⟨ha,hb⟩ := right_paths a _ (pathMap detach _ w)
  rw [ha,hb]
  obtain ⟨hx,hy,hz⟩ := detach_paths _ w
  dsimp only [lift,score,state,Function.comp_def,Pi.add_apply]
  rw [hx,hy,hz,leaf_map]
  rw [hq (leaf L (pathFst _ w)) _ (leaf_map _ L _)]
  rw [add_right_comm]
  rfl

end Decor

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
