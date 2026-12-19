-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FairGram

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Fusion

open PartOneProof.Kernel

open Batch Counts

variable {A : Type}

lemma split (G : List A → ℝ) (ho : Sym G) (hg : Represented (defect G)) (x y : Batch A) :
    (x.merge x).avg G + (y.merge y).avg G ≤ 2*(x.merge y).avg G := by
  let μ : Bool → Batch A := fun b => if b then x else y
  have he := gram_diag (Batch.avg_gram hg μ) true false
  unfold defect at he
  simp only [μ,Bool.false_eq_true,ite_true,ite_false,avg_sub,avg_add,avg_const] at he
  have hh : y.avg (fun a => x.avg (fun b => G (a++b))) = x.avg (fun a => y.avg (fun b => G (a++b))) := by
    rw [avg_swap]
    congr 1; funext xs
    congr 1; funext ys
    exact ho List.perm_append_comm
  rw [hh] at he
  simp only [avg_merge]
  linarith

lemma shuffle (G : List A → ℝ) (ho : Sym G) (x y z w : Batch A) :
    ((x.merge y).merge (z.merge w)).avg G =
    ((x.merge z).merge (y.merge w)).avg G := by
  simp only [avg_merge]
  congr 1; funext a
  rw [avg_swap y z]
  congr 1; funext b
  congr 1; funext c
  congr 1; funext d
  rw [← List.append_assoc,← List.append_assoc,List.append_assoc a c,List.append_assoc a b]
  exact ho ((List.perm_append_comm.append_left _).append_right _)

def mixed (G : List A → ℝ) (x y : Batch A) (i j : ℕ) :=
  ((x.rep i).merge (y.rep j)).avg G

lemma mixed_join (G : List A → ℝ) (ho : Sym G) (x y : Batch A) (i j k l : ℕ) :
    (((x.rep i).merge (y.rep j)).merge ((x.rep k).merge (y.rep l))).avg G =
      mixed G x y (i+k) (j+l) := by
  rw [shuffle G ho]
  simp only [mixed,avg_merge,avg_rep_add]

lemma mixed_mid (G : List A → ℝ) (ho : Sym G) (hg : Represented (defect G))
    (x y : Batch A) (i j k l : ℕ) :
    mixed G x y (i+i) (j+j) + mixed G x y (k+k) (l+l) ≤
      2*mixed G x y (i+k) (j+l) := by
  rw [← mixed_join G ho,← mixed_join G ho,← mixed_join G ho]
  exact split G ho hg _ _

def increase (G : List A → ℝ) (x y : Batch A) (i j : ℕ) :=
  mixed G x y i j - mixed G x y (i+j) 0

lemma double_inc (G : List A → ℝ) (ho : Sym G) (hg : Represented (defect G))
    (x y : Batch A) (i j : ℕ) :
    increase G x y (i+i) (j+j) ≤ 2*increase G x y (i+i+j) j := by
  have h := mixed_mid G ho hg x y i j (i+j) 0
  simp only [add_zero,← add_assoc] at h
  rw [show i+j+i+j = i+i+j+j by omega] at h
  unfold increase
  simp only [← add_assoc]
  linarith

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
