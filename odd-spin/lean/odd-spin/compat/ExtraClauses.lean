-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import OldTest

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

variable {p k L N : ℕ}

lemma ignore_left {A B : Type} [Fintype A] [Fintype B] (U : KernelTower A (L+1))
    (T : KernelTower B (L+1)) (f : FinitePath B (L+1) → ℝ) :
    backwardLog _ (KernelTower.prod _ U T) (gridExponents L) (fun w => f (pathSnd _ w)) =
      backwardLog _ T (gridExponents L) f := by
  simpa only [backwardLog_const _ U _ (fun i => (gridExponents_pos L i).ne'),zero_add] using
    backwardLog_prod_add _ U T (gridExponents L) (fun _ => 0) f

def extra (F : Table κ p) (L : ℕ) (e : Fin k → κ) : Question L (Inputs k (p+1)) where
  β := Unit
  U := emptyTower Unit _
  H _ s := ∑ i, F (e i) (fun l => s (i,l))

def bonds (F : Table κ p) (e : Fin k → κ) (s : Inputs k (p+1) → Source L) :=
  backwardLog _ (Trow s) (gridExponents L) (fun w =>
    ∑ i, F (e i) (fun l => readRow s w (i,l)))

omit [Fintype κ] [Nonempty κ] in
lemma bonds_succ (F : Table κ p) (e : Fin (k+1) → κ) (s : Inputs (k+1) (p+1) → Source L) :
    bonds F e s = edgeVal L F (e 0) (code ∘ firstRow s) + bonds F (e ∘ Fin.succ) (nextRows s) := by
  let x := firstRow s
  let y := nextRows s
  let f := fun w => F (e 0) (readRow x w)
  let g := fun w => ∑ i : Fin k, F (e i.succ) (fun l => readRow y w (i,l))
  have h : backwardLog _ (Trow x) (gridExponents L) f = edgeVal L F (e 0) (code ∘ x) :=
    backwardLog_encode L (fun i => (x i).T) (fun i => (x i).V) (F (e 0))
      _ (gridExponents_last L) (fun i => (x i).inside)
  refine Eq.trans ?_ (congrArg (· + bonds F (e ∘ Fin.succ) y) h)
  refine Eq.trans ?_ (backwardLog_prod_add _ (Trow x) (Trow y) (gridExponents L) f g)
  refine Eq.trans ?_ (backwardLog_of_projects _ (columns_proj (cut k (p+1)) _ (fun i => (s i).T))
    (gridExponents L) (fun w => f (pathFst _ w) + g (pathSnd _ w)))
  unfold bonds
  congr 1; funext w
  rw [Fin.sum_univ_succ]
  obtain ⟨hl,hr⟩ := columns_paths (cut k (p+1)) _ w
  exact congrArg₂ (·+·)
    (congrArg (F (e 0)) (funext fun l => congrArg (s (0,l)).V (hl l).symm))
    (Finset.sum_congr rfl fun i _ =>
      congrArg (F (e i.succ)) (funext fun l => congrArg (s (i.succ,l)).V (hr (i,l)).symm))

omit [Fintype κ] [Nonempty κ] in
lemma apart_extra (F : Table κ p) (e : Fin k → κ) (s : Inputs k (p+1) → Source L) :
    apart (extra F L e) s = ∑ i, edgeVal L F (e i) (fun l => code (s (i,l))) := by
  refine Eq.trans (show apart _ _ = bonds F e s from
    ignore_left (emptyTower Unit _) (Trow s) (fun w => ∑ i, F (e i) (fun l => readRow s w (i,l)))) ?_
  induction k with
  | zero =>
    simp only [bonds,Finset.univ_eq_empty,Finset.sum_empty]
    exact backwardLog_const _ _ _ (fun i => (gridExponents_pos L i).ne') _
  | succ k ih =>
    rw [bonds_succ,ih,Fin.sum_univ_succ]
    rfl

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
