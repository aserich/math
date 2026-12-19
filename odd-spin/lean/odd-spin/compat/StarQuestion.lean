-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Branches

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {k p L N : ℕ}

def starTest (F : Table κ p) (j : Fin (p+1)) (e : Fin k → κ) (S : Point L) :
    Question L (Inputs k p) where
  β := S.Ω
  U := S.T
  H y s := S.H y + ∑ i, F (e i) (join j (S.V y) (fun l => s (i,l)))

omit [Fintype κ] [Nonempty κ] in
lemma apart_star (F : Table κ p) (j : Fin (p+1)) (e : Fin k → κ) (S : Point L)
    (s : Inputs k p → Source L) :
    apart (starTest F j e S) s =
    value (expand F j S (List.ofFn (fun i => (fun l => s (i,l),e i)))) := by
  induction k generalizing S with
  | zero =>
    simp only [apart,observe,starTest,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      List.ofFn_zero,expand]
    exact backwardLog_prod_fst _ _ _ _ _
  | succ k ih =>
    rw [in_parts,List.ofFn_succ,expand]
    refine Eq.trans ?_ (ih (e ∘ Fin.succ) (act S (arm (F (e 0)) j (firstRow s))) (nextRows s))
    unfold apart observe
    congr 1; funext w
    dsimp only [starTest,act,arm,Function.comp_apply,readRow]
    rw [Fin.sum_univ_succ,← add_assoc]
    simp only [fill,Fin.cases_zero,Fin.cases_succ]
    rfl

omit [Fintype κ] [Nonempty κ] in
lemma predict_star (R : Population L N) (F : Table κ p) (j : Fin (p+1))
    (e : Fin k → κ) (S : Point L) :
    predict R (starTest F j e S) = output F j R.law R.src S e := by
  unfold predict
  simp_rw [apart_star]
  exact curry_law R.law (fun z : Fin k → Fin p → _ =>
    value (expand F j S (List.ofFn (fun i => (R.src ∘ z i,e i)))))

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
