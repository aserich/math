-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Rectangle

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

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {N L : ℕ}

def beside (Q : Question L I) (W : Question L J) : Question L (I ⊕ J) where
  β := Q.β × W.β
  U := KernelTower.prod _ Q.U W.U
  H y s := Q.H (pathFst _ y) (s ∘ Sum.inl) + W.H (pathSnd _ y) (s ∘ Sum.inr)

lemma apart_beside (Q : Question L I) (W : Question L J) (s : I ⊕ J → Source L) :
    apart (beside Q W) s = apart Q (s ∘ Sum.inl) + apart W (s ∘ Sum.inr) := by
  let f := fun a b => Q.H a (readRow (s ∘ Sum.inl) b)
  let g := fun a b => W.H a (readRow (s ∘ Sum.inr) b)
  let e := Equiv.refl (I ⊕ J)
  refine Eq.trans ?_ (rectangle _ Q.U W.U (Trow (s ∘ Sum.inl)) (Trow (s ∘ Sum.inr)) _ f g)
  refine split_rhs (beside Q W).U (columns_proj e _ (fun i => (s i).T)) (gridExponents L)
    (fun a b => (beside Q W).H a (readRow s b))
    (fun a b => f (pathFst _ a) (pathFst _ b) + g (pathSnd _ a) (pathSnd _ b)) ?_
  intro a b
  obtain ⟨hl,hr⟩ := columns_paths e _ b
  exact congrArg₂ (·+·)
    (congrArg (Q.H (pathFst _ a)) (funext fun i => congrArg (s (.inl i)).V (hl i).symm))
    (congrArg (W.H (pathSnd _ a)) (funext fun i => congrArg (s (.inr i)).V (hr i).symm))

lemma predict_beside (R : Population L N) (Q : Question L I) (W : Question L J) :
    predict R (beside Q W) = predict R Q + predict R W := by
  unfold predict
  simp_rw [apart_beside]
  refine Eq.trans (columns_law (Equiv.refl (I ⊕ J)) (fun _ => R.law)
    (fun z => apart Q (R.src ∘ z.1) + apart W (R.src ∘ z.2))) ?_
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
