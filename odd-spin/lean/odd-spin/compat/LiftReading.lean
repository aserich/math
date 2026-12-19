-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LiftTest

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {L N p k : ℕ}

namespace Decor

lemma lift_tested (D : Decor L N) (E : Energy N) {I : Type} (Q : Question L I)
    (i : I → Fin N) (G : Energy (N+1)) (b : Block (L+1)) (t : Fin (N+1))
    (a : Spin × b.α → Q.β)
    (ht : Projects a (L+1) (KernelTower.prod _ (emptyTower Spin (L+1)) b.T) Q.U)
    (hq : ∀ (σ : Spins (N+1)) y,
      leaf L (pathFst _ y) = σ 0 →
      Q.H (pathMap a _ y) (fun d => σ (i d).succ) = G σ + b.A (pathSnd _ y) (σ t)) :
    D.combined E Q i = D.lift.tested b t (liftOldEnergy E + G) := by
  have hp := Projects.comp _ (transfer_proj (L+1) N D.U b.T)
    (Projects.prod _ (refl_proj _ D.tower) ht)
  unfold combined
  rw [← backwardLog_of_projects _ hp]
  unfold tested
  congr 1; funext w
  rw [pathMap_comp]
  obtain ⟨ha,hb⟩ := right_paths a _ (pathMap transfer _ w)
  rw [ha,hb]
  obtain ⟨hx,hy,hz,hb'⟩ := transfer_paths _ w
  dsimp only [lift,score,state,Function.comp_def,Pi.add_apply]
  rw [hx,hz,leaf_map]
  rw [hq (leaf L (pathFst _ (pathFst _ w))) _ (by rw [hy,leaf_map])]
  rw [hb',← add_assoc,add_right_comm _ _ (G _)]
  rfl

end Decor

def incident (F : Table κ p) (j : Fin (p+1)) (e : Fin k → κ) (i : Inputs k p → Fin N) :
    Energy (N+1) := fun σ => ∑ r, F (e r) (join j (σ 0) (fun l => σ (i (r,l)).succ))

def separate (F : Table κ p) (e : Fin k → κ) (i : Inputs k (p+1) → Fin N) :
    Energy N := fun σ => ∑ r, F (e r) (fun l => σ (i (r,l)))

omit [Fintype κ] [Nonempty κ] in
lemma combined_raw (D : Decor L N) (E : Energy N) (F : Table κ p) (j : Fin (p+1))
    (e : Fin k → κ) (i : Inputs k p → Fin N) (c : κ) :
    D.combined E (Cavity.plain F L j k e c) i = D.lift.free (liftOldEnergy E + incident F j e i) := by
  refine D.lift_free E _ i _ id (refl_proj _ _) ?_
  intro σ y hy
  simp only [pathMap_id,Cavity.plain,Raw,starTest,zeroPoint,zero_add,hy,incident]

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
