-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Reversal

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

structure Batch (A : Type) where
  α : Type
  [finite : Fintype α]
  P : FiniteLaw α
  items : α → List A

attribute [instance] Batch.finite

namespace Batch

variable {A : Type} {X : Type*}

def avg (x : Batch A) (f : List A → ℝ) := x.P.expect fun a => f (x.items a)

def empty (A : Type) : Batch A := ⟨Unit, FiniteLaw.uniform, fun _ => []⟩

def merge (x y : Batch A) : Batch A :=
  ⟨x.α × y.α,x.P.bind (fun _ => y.P),fun z => x.items z.1 ++ y.items z.2⟩

def rep (x : Batch A) : ℕ → Batch A
  | 0 => empty A
  | k+1 => merge x (x.rep k)

lemma avg_const (x : Batch A) (c : ℝ) : x.avg (fun _ => c) = c := x.P.expect_const c

lemma avg_add (x : Batch A) (f g : List A → ℝ) :
    x.avg (fun l => f l + g l) = x.avg f + x.avg g := x.P.expect_add _ _

lemma avg_sub (x : Batch A) (f g : List A → ℝ) :
    x.avg (fun l => f l - g l) = x.avg f - x.avg g := x.P.expect_sub _ _

lemma avg_mul (x : Batch A) (c : ℝ) (f : List A → ℝ) :
    x.avg (fun l => c*f l) = c * x.avg f := x.P.expect_mul_left _ _

lemma avg_swap (x y : Batch A) (g : List A → List A → ℝ) :
    x.avg (fun l => y.avg (g l)) = y.avg (fun k => x.avg (fun l => g l k)) :=
  x.P.expect_comm y.P (fun a b => g (x.items a) (y.items b))

lemma avg_empty (g : List A → ℝ) : (empty A).avg g = g [] := (empty A).P.expect_const (g [])

lemma avg_merge (x y : Batch A) (g : List A → ℝ) :
    (x.merge y).avg g = x.avg (fun a => y.avg (fun b => g (a++b))) :=
  FiniteLaw.expect_bind x.P (fun _ => y.P) (fun z => g (x.items z.1 ++ y.items z.2))

lemma avg_rep_add (x : Batch A) (g : List A → ℝ) (i j : ℕ) :
    (x.rep (i+j)).avg g = (x.rep i).avg (fun a => (x.rep j).avg (fun b => g (a++b))) := by
  induction i generalizing g with
  | zero => simp [rep,avg_empty]
  | succ i ih =>
    rw [Nat.succ_add,rep,avg_merge,rep,avg_merge]
    simp_rw [ih,List.append_assoc]

lemma avg_gram {K : List A → List A → ℝ} (h : Represented K) (μ : X → Batch A) :
    Represented (fun x y => (μ x).avg (fun a => (μ y).avg (K a))) :=
  gram_mean h (fun x => (μ x).P) (fun x => (μ x).items)

end Batch

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
