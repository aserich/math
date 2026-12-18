module
public import Bethe.GWActivity

@[expose] public section
namespace Bethe.GW.Data
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W c w : ℝ} (D : Data W) (hw : 0 ≤ w)

variable [D.Positive]

def eraseAt (f : Orchard (Bond W × Tip W)) : Orchard (Bond w × Tip w) :=
  Prod.map (change hw) (clearTip hw) ∘ f

def repaintHalf (h : D.branches.H) : (D.activity hw).branches.H :=
  (clearTip hw h.1,eraseAt hw ∘ h.2)

def repaintArm (z : D.branches.Arm) : (D.activity hw).branches.Arm :=
  (change hw z.1,D.repaintHalf hw z.2)

def repaintTree (v : D.branches.V) : (D.activity hw).branches.V :=
  (clear hw v.1,D.repaintArm hw ∘ v.2)

theorem erase_law :
    MeasurePreserving (eraseAt hw) D.fresh.μ (D.activity hw).fresh.μ :=
  run ((D.change_law hw).prod (D.tip_law hw)) (List ℕ)

theorem repaint_half_preserves :
    MeasurePreserving (D.repaintHalf hw) D.branches.ν (D.activity hw).branches.ν :=
  (D.tip_law hw).prod (@run _ _ _ _ _ _ D.fresh.prob (D.activity hw).fresh.prob _ (D.erase_law hw) ℕ)

set_option synthInstance.maxSize 512 in
theorem repaint_preserves :
    MeasurePreserving (D.repaintTree hw) D.branches.vertices (D.activity hw).branches.vertices :=
  (D.clear_law hw).prod (run ((D.change_law hw).prod (D.repaint_half_preserves hw)) ℕ)

theorem repainted_tip (h : D.branches.H) :
    (D.activity hw).branches.tip (D.repaintHalf hw h) = clearTip hw (D.branches.tip h) := rfl
theorem repainted_limbs (h : D.branches.H) :
    (D.activity hw).branches.limbs (D.repaintHalf hw h) = D.repaintArm hw ∘ D.branches.limbs h := rfl

theorem repainted_close (t : Tip W) (z : ℕ → D.branches.Arm) :
    D.repaintHalf hw (D.branches.close t z) =
      (D.activity hw).branches.close (clearTip hw t) (D.repaintArm hw ∘ z) := by
  apply (D.activity hw).branches.openAt.injective
  change ((D.activity hw).branches.tip (D.repaintHalf hw (D.branches.close t z)),
    (D.activity hw).branches.limbs (D.repaintHalf hw (D.branches.close t z))) = _
  rw [repainted_tip,repainted_limbs,Branch.tip,Branch.limbs,Branch.open_close,Branch.open_close]

theorem repainted_own (v : D.branches.V) (i : ℕ) :
    D.repaintHalf hw (D.branches.own v i) =
      (D.activity hw).branches.own (D.repaintTree hw v) i :=
  D.repainted_close hw _ _

theorem repainted_attach (h : D.branches.H) (e : Bond W) (g : D.branches.H) :
    D.repaintTree hw (D.branches.attach h e g) =
      (D.activity hw).branches.attach (D.repaintHalf hw h) (change hw e) (D.repaintHalf hw g) := by
  unfold repaintTree Branch.attach
  rw [repainted_limbs,show (D.activity hw).branches.port (D.repaintHalf hw h) = D.branches.port h from rfl]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i = D.branches.port h <;> simp [splice,hi,repaintArm]

theorem repainted_move (v : D.branches.V) (i : ℕ) :
    D.repaintTree hw (D.branches.move v i) =
      (D.activity hw).branches.move (D.repaintTree hw v) i := by
  rw [Branch.move,repainted_attach,repainted_own]
  rfl

theorem repainted_code (P : Paint) (r : ℕ) (v : D.branches.V) :
    (D.branches.uniform hw).code P r v =
      (D.activity hw).limitTree.code P r (D.repaintTree hw v) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    refine Tree.code_intro (ih v) (Equiv.refl _) (fun _ => rfl) (fun i => ?_)
    exact (ih (D.branches.move v i.val)).trans
      (congrArg ((D.activity hw).limitTree.code P r) (D.repainted_move hw v i.val))

set_option synthInstance.maxSize 512 in
theorem activity_same : (D.branches.uniform hw).Same (D.activity hw).limitTree := by
  intro P r f _
  have hm := meas_discrete f ((D.activity hw).limitTree.mcode P r)
  refine Eq.trans ?_ (expectation (D.repaint_preserves hw) hm)
  exact integral_congr_ae (Eventually.of_forall fun v => congrArg f (D.repainted_code hw P r v))

theorem activity_gap :
    Excess.gap D.limitTree c w =
      (D.activity hw).limitTree.bethe c - (D.activity hw).limitTree.B₀ c := by
  rw [Excess.gap_eq _ _ hw]
  change (D.branches.uniform hw).bethe c - (D.branches.uniform hw).B₀ c = _
  rw [(D.activity_same hw).bethe,D.branches.uniform_base,(D.activity hw).base (D.one_weight hw),
    D.mean_activity]

end
end Bethe.GW.Data
