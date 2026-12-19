module

public import MultiView.Recovery
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Absolute errors in the objective. Even a plan moving extremely little
mass loses an amount proportional to that mass. -/

namespace MultiView.Three
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def value (w z : Triple I → ℝ) : ℝ := ∑ e, z e * w e

/-- Perturbations here can be adversarial and depend on the entire input.
The tolerance is per tuple, after summing the three transformed scores. -/
def Stable (W : Tables I) (η : ℝ) : Prop :=
  ∀ w : Triple I → ℝ, (∀ e, |w e - weight W e| ≤ η) →
    ∀ z, Feasible z → z ≠ identityPlan → value w z < value w identityPlan

theorem Stable.exact {W : Tables I} {η : ℝ} (h : Stable W η) (hn : 0 ≤ η) :
    Recovers W := by
  exact ⟨identity_feasible, h (weight W) (by simpa using fun _ : Triple I => hn)⟩

theorem value_gap (u : Triple I → ℝ) {z : Triple I → ℝ} (hz : Feasible z) :
    value u z - value u identityPlan = ∑ e, z e * (u e - u (e.1,e.1,e.1)) := by
  have hdiag : value u identityPlan = ∑ i, u (i,i,i) := by
    unfold value
    rw [← identity_feasible.first.eval (fun i => u (i,i,i))]
    apply sum_congr rfl
    rintro ⟨a,b,c⟩ _
    simp only [identityPlan, correct]
    split <;> grind
  rw [hdiag, ← hz.first.eval (fun i => u (i,i,i))]
  simp only [value, mul_sub, sum_sub_distrib]

theorem perturbation (W : Tables I) {η : ℝ} {w : Triple I → ℝ}
    (he : ∀ e, |w e - weight W e| ≤ η) {z : Triple I → ℝ} (hz : Feasible z) :
    value w z - value w identityPlan ≤
      objective W z - objective W identityPlan + wrong z * (2*η) := by
  change _ ≤ value (weight W) z - value (weight W) identityPlan + _
  rw [value_gap _ hz, value_gap _ hz, wrong, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  split
  · next hc =>
      rcases e with ⟨a,b,c⟩
      change a = b ∧ a = c at hc
      obtain ⟨rfl,rfl⟩ := hc
      simp
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hz.nonneg e)
    linarith only [(abs_le.mp (he e)).2, (abs_le.mp (he (e.1,e.1,e.1))).1]

/-- A positive margin per unit of wrong mass makes the LP stable. -/
theorem stable_at_margin {S : Tables I} {A B D ε ℓ η : ℝ} {r : ℕ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 0 < ℓ) (hr : 16 ≤ (r : ℝ)*ε)
    (hAB : (4+3*ε/2)*ℓ ≤ A+B) (hAD : (4+3*ε/2)*ℓ ≤ A+D)
    (hBD : (4+3*ε/2)*ℓ ≤ B+D)
    (h : Good S A B D ((1+ε/8)*ℓ) (3^(r+1))) (ht : η ≤ ε/16*ℓ) :
    Stable (transformed S A B D) η := by
  let L := (1+ε/8)*ℓ
  let δ := ε/4*ℓ
  let c := fun i => L - fluctuation S A B D i
  have hupper : ∀ i, c i ≤ L := by
    intro i
    refine sub_le_self _ (add_nonneg (add_nonneg (down_nonneg _ _) (down_nonneg _ _))
      (down_nonneg _ _))
  have hb : L < (r:ℝ) * (δ - 2*η) := by
    unfold L δ
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right hr hn.le, mul_le_mul_of_nonneg_right he1 hn.le, hn]
  intro w hw z hz hne
  have hg := assignment_gap (transformed S A B D) c (δ := δ) (by unfold δ; positivity)
    (h.nonneg (Nat.one_le_pow _ 3 (by decide))) hupper (transformed_nonneg _ _ _ _)
    h.budget (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ r))
    (fun i => cut_losses A B D _ _ _ L δ
      (by unfold L δ; linarith) (by unfold L δ; linarith) (by unfold L δ; linarith)) hz
  have hh := mul_lt_mul_of_pos_left hb (hz.wrong_pos hne)
  by_contra! hfail
  have hv := (sub_nonneg.mpr hfail).trans (perturbation _ hw hz)
  linarith only [hg, hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hv]

end
end MultiView.Three
