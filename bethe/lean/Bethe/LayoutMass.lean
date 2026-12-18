module
public import Bethe.Layout

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

namespace Pattern
variable {r : ℕ} (A : Pattern r) {W c : ℝ} {D : Data W} (K : Fields D) (P : Paint)

def sitesMass := ∏ v : A.Node, siteProb K P (A.deg v) (A.info v).site
def bondsMass (D : Data W) := ∏ e : A.Link, bondProb D P (A.info e.val).bond
def paintMass := A.sitesMass K P * A.bondsMass P D
def perLayout (C : Config) :=
  C.total⁻¹ ^ Fintype.card A.Link * A.paintMass K P * C.size⁻¹ ^ 2

theorem paint_nn : 0 ≤ A.paintMass K P :=
  mul_nonneg (prod_nonneg fun _ _ => measureReal_nonneg)
    (prod_nonneg fun _ _ => measureReal_nonneg)

theorem perLayout_nn (C : Config) : 0 ≤ A.perLayout K P C :=
  mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
    (A.paint_nn K P)) (sq_nonneg _)

end Pattern

namespace Layout
variable {r : ℕ} {A : Pattern r} {C : Config} (X : Layout A C) {W c : ℝ} {D : Data W} {P : Paint}

variable (K : Fields D)

theorem field_prob (P : Paint) :
    (C.fields K).real (X.fieldSet P W) = A.sitesMass K P := by
  rw [Config.fields,fieldSet,product_prob _ X.inj (fun _ => ink_meas ..)]
  exact prod_congr rfl fun v _ => by rw [X.degree];rfl

theorem edge_prob {σ : C.Wire} (h : X.request.holds σ) (D : Data W) (P : Paint) :
    (copies C.E D.weights).real (X.edgeSet P W σ) = A.bondsMass P D := by
  rw [copies,edgeSet,product_prob _ (X.request.edges h) (fun _ => ink_meas ..)]
  rfl

theorem prob_event (P : Paint) :
    (C.pairLaw K).real (X.event P W) =
      (equiprobable C.Wire).real {σ | X.request.holds σ} *
        A.paintMass K P * C.size⁻¹ ^ 2 := by
  rw [Config.pairLaw,X.event_eq,measureReal_prod_prod,C.roots_prob]
  congr 1
  apply uniform_slices (X.colors_meas P W)
  intro σ
  change (C.colors K).real {z : C.Colors W | X.request.holds σ ∧
    z ∈ X.fieldSet P W ×ˢ X.edgeSet P W σ} = _
  by_cases h : X.request.holds σ
  · simp only [h,true_and,Set.ofPred_mem_eq,ite_true]
    rw [Config.colors,measureReal_prod_prod,X.field_prob K,X.edge_prob h]
    rfl
  simp [h]

theorem lower (P : Paint) (ht : 0 < C.total) :
    A.perLayout K P C ≤ (C.pairLaw K).real (X.event P W) := by
  rw [X.prob_event K]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (X.request.probability ht) (A.paint_nn K P)) (sq_nonneg _)

end Layout
end
end Bethe.CM
