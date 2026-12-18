module
public import Bethe.GWDecouple

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

/-- An elementary coding of independent copies indexed by all
finite words. The empty word is the root. -/
abbrev Orchard (A : Type) := List ℕ → A

namespace Orchard
variable {A : Type} [MeasurableSpace A]

def child (x : Orchard A) (i : ℕ) (l : List ℕ) := x (i::l)
def fill (a : A) (y : ℕ → Orchard A) : Orchard A
  | [] => a
  | i::l => y i l

def openWord (A : Type) [MeasurableSpace A] : Orchard A ≃ᵐ A × (ℕ → Orchard A) where
  toFun x := (x [], child x)
  invFun z := fill z.1 z.2
  left_inv x := funext (fun l => by cases l <;> rfl)
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply []).prodMk (Measurable.of_eval fun i =>
    Measurable.of_eval fun l => measurable_pi_apply (i::l))
  measurable_invFun := by
    refine Measurable.of_eval fun l => ?_
    cases l with
    | nil => exact measurable_fst
    | cons i l => exact (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)

theorem product (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (openWord A) (copies (List ℕ) μ)
      (μ.prod (copies ℕ (copies (List ℕ) μ))) := by
  let f (z : ℕ × List ℕ) := z.1::z.2
  have hf : Function.Injective f := by
    rintro ⟨i,l⟩ ⟨j,r⟩ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  exact ((MeasurePreserving.id μ).prod (regroup ℕ (List ℕ) μ)).comp
    (split μ [] (g:=f) (fun z => List.cons_ne_nil z.1 z.2) hf)

end Orchard

/-- An arm includes its connecting bond and a descendant half-tree. -/
structure Forest {W : ℝ} (D : Data W) where
  C : Type
  [ms : MeasurableSpace C]
  μ : Measure C
  [prob : IsProbabilityMeasure μ]
  view : C ≃ᵐ Bond W × Tip W × (ℕ → C)
  law : MeasurePreserving view μ (D.bonds.prod (D.palm.prod (copies ℕ μ)))

attribute [instance] Forest.ms Forest.prob

namespace Forest
variable {W : ℝ} {D : Data W} [D.Positive] (F : Forest D)

abbrev branch : Branch D where
  H := Tip W × (ℕ → F.C)
  ν := D.palm.prod (copies ℕ F.μ)
  openAt := MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (MeasurableEquiv.piCongrRight (fun _ : ℕ => F.view))
  law := (MeasurePreserving.id D.palm).prod (run F.law ℕ)

end Forest

namespace Data
variable {W c : ℝ} (D : Data W)

variable [D.Positive]

def fresh : Forest D where
  C := Orchard (Bond W × Tip W)
  μ := copies (List ℕ) (D.bonds.prod D.palm)
  view := (Orchard.openWord _).trans MeasurableEquiv.prodAssoc
  law := (Orchard.product (D.bonds.prod D.palm)).trans
    (measurePreserving_prodAssoc D.bonds D.palm _)

/-- The Galton--Watson law with the prescribed degree distribution.
Every prospective child gets an independent bond and an incidence-
biased tip. Unused prospective children are ignored. -/
abbrev branches := D.fresh.branch
abbrev limitTree := D.branches.tree

theorem finite_mean : D.limitTree.FiniteMean := D.branches.finite

theorem mean_degree :
    (∫ v, (D.limitTree.degree v : ℝ) ∂D.limitTree.μ) = D.mean := by
  simp only [limitTree,Branch.degree]
  exact expectation (measurePreserving_fst (ν:=D.branches.grove))
    (meas_discrete (fun i : ℕ => (i:ℝ)) measurable_fst)

end Data
end
end Bethe.GW
