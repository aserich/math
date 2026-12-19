-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Rows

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

variable {k p L : ℕ} {I : Type} [Fintype I] [DecidableEq I]

abbrev Trow (s : I → Source L) := KernelTower.pi _ (fun i => (s i).T)
def readRow (s : I → Source L) (y : FinitePath ((i : I) → (s i).α) (L+1)) :=
  fun i => (s i).V (FinitePath.proj _ y i)

def nextRows (s : Inputs (k+1) p → Source L) := fun i : Inputs k p => s (i.1.succ,i.2)
def firstRow (s : Inputs (k+1) p → Source L) := fun i : Fin p => s (0,i)

def fill (x : Fin p → Spin) (xs : Inputs k p → Spin) (i : Inputs (k+1) p) : Spin :=
  Fin.cases (x i.2) (fun j => xs (j,i.2)) i.1

lemma in_parts (Q : Question L (Inputs (k+1) p)) (s : Inputs (k+1) p → Source L) :
    apart Q s =
      backwardLog _ (KernelTower.prod _ (KernelTower.prod _ Q.U (Trow (firstRow s)))
        (Trow (nextRows s))) (gridExponents L) (fun w =>
          Q.H (pathFst _ (pathFst _ w))
            (fill (readRow (firstRow s) (pathSnd _ (pathFst _ w)))
              (readRow (nextRows s) (pathSnd _ w)))) := by
  let m := gridExponents L
  let u := Trow (firstRow s)
  let v := Trow (nextRows s)
  let g := fun a b => Q.H a
    (fill (readRow (firstRow s) (pathFst _ b)) (readRow (nextRows s) (pathSnd _ b)))
  refine (split_rhs Q.U (columns_proj (cut k p) _ (fun i => (s i).T)) m
    (fun a b => Q.H a (readRow s b)) g ?_).trans ?_
  · intro a b
    obtain ⟨hl,hr⟩ := columns_paths (cut k p) _ b
    apply congrArg (Q.H a)
    funext i
    rcases i with ⟨i,l⟩
    cases i using Fin.cases with
    | zero =>
      simp only [fill,Fin.cases_zero,readRow]
      exact congrArg (s (0,l)).V (hl l).symm
    | succ i =>
      simp only [fill,Fin.cases_succ,readRow]
      exact congrArg (s (i.succ,l)).V (hr (i,l)).symm
  · change backwardLog _ (KernelTower.prod _ Q.U (KernelTower.prod _ u v)) m
      (fun w => g (pathFst _ w) (pathSnd _ w)) = _
    rw [← backwardLog_of_projects _ (assoc_projects _ Q.U u v)]
    congr 1; funext w
    obtain ⟨ha,hb,hc⟩ := assoc_paths _ w
    unfold g
    rw [ha,hb,hc]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
