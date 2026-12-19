-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LiftReading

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

omit [Fintype κ] [Nonempty κ] in
lemma combined_fresh (D : Decor L N) (E : Energy N) (F : Table κ p) (j : Fin (p+1))
    (v : control L p) (e : Fin k → κ) (i : Inputs k p → Fin N) (c : κ) :
    D.combined E (Cavity.fresh F j v k e c) i =
      D.lift.tested (atom F (v,c)) 0 (liftOldEnergy E + incident F j e i) := by
  refine D.lift_tested E _ i _ _ _ id (refl_proj _ _) ?_
  intro σ y hy
  change FinitePath (Spin × Aux v) (L+1) at y
  change leaf L (pathFst _ y) = σ 0 at hy
  simp only [Cavity.fresh,changed,starTest,feed,zeroPoint,atom,hy,incident,zero_add,pathMap_id]
  rw [add_comm]

omit [Fintype κ] [Nonempty κ] in
lemma combined_old (D : Decor L N) (E : Energy N) (F : Table κ p) (j : Fin (p+1))
    (v : control L p) (e : Fin k → κ) (i : Inputs k p ⊕ Unit → Fin N) (c : κ) :
    D.combined E (veteran F j v k e c) i =
      D.lift.tested (atom F (v,c)) (i (.inr ())).succ
        (liftOldEnergy E + incident F j e (i ∘ Sum.inl)) := by
  refine D.lift_tested E _ i _ _ _ id (refl_proj _ _) ?_
  intro σ y hy
  change FinitePath (Spin × Aux v) (L+1) at y
  change leaf L (pathFst _ y) = σ 0 at hy
  simp only [veteran,oldTest,beside,unaryTest,starTest,zeroPoint,atom,hy,incident,zero_add,pathMap_id,
    Function.comp_def]

omit [Fintype κ] [Nonempty κ] in
lemma combined_batch (D : Decor L N) (E : Energy N) (F : Table κ p)
    (e : Fin k → κ) (i : Inputs k (p+1) → Fin N) (c : κ) :
    D.combined E (batch F L k e c) i = D.free (E + separate F e i) := by
  unfold Decor.combined Decor.free
  refine Eq.trans ?_ (backwardLog_prod_fst _ D.tower (batch F L k e c).U _ _)
  congr 1; funext w
  simp only [batch,extra,separate,Decor.score,Function.comp_def,Pi.add_apply,add_right_comm]

#print axioms combined_fresh
#print axioms combined_old

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
