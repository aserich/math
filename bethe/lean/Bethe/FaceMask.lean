module
public import Bethe.CubeFacts
public import Bethe.Association

@[expose] public section
namespace Bethe.Graph.Span
noncomputable section
open Finset Real Cube
open scoped Classical

variable {I : Type} [Fintype I]

def mask : (I → Bool) ≃ Finset I where
  toFun x := univ.filter (fun i => x i = true)
  invFun A i := decide (i ∈ A)
  left_inv x := by funext i; simp
  right_inv A := by ext; simp

@[simp] theorem mem_mask {x : I → Bool} {i : I} : i ∈ mask x ↔ x i = true := by
  simp [mask]

theorem mask_inf (x y : I → Bool) : mask (x ⊓ y) = mask x ∩ mask y := by
  ext i
  simp [Pi.inf_apply]

theorem mask_sup (x y : I → Bool) : mask (x ⊔ y) = mask x ∪ mask y := by
  ext i
  simp [Pi.sup_apply]

variable {G : Graph} {m : ℕ} {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

theorem weight_cube (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    LSM (fun x => G.weight c b w (mask x)) := by
  intro x y
  dsimp only
  rw [mask_inf,mask_sup]
  apply weight_lsm hc hb hw

theorem clusters_cube (hc : 0 < c) (hb : 0 ≤ b) :
    LSM (fun x => G.clusters c b (mask x)) := by
  intro x y
  simpa only [weight,prod_const_one,one_mul] using
    weight_cube hc hb (w:=fun _ => 1) (fun _ => zero_le_one) x y

theorem clusters_anti (hc : 0 < c) (hb : 0 ≤ b) {A B : Finset G.E} (h : A ⊆ B) :
    G.clusters c b B ≤ G.clusters c b A := by
  suffices ∀ D : Finset G.E, G.clusters c b (D ∪ A) ≤ G.clusters c b A by
    simpa [union_eq_left.mpr h] using this B
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D _ ih =>
    rw [insert_union,clusters_insert hc]
    exact (mul_le_of_le_one_right (clusters_pos hc _ _).le (ratio_allowed hc hb _ _).2).trans ih

def flat : (I → Fin m → Bool) ≃ Finset (I × Fin m) :=
  (Equiv.curry I (Fin m) Bool).symm.trans mask

@[simp] theorem mem_flat {X : I → Fin m → Bool} {e : I} {i : Fin m} :
    (e,i) ∈ flat X ↔ X e i = true := mem_mask (x:=Function.uncurry X)

theorem flat_inf (X Y : I → Fin m → Bool) : flat (X ⊓ Y) = flat X ∩ flat Y := by
  ext ⟨e,i⟩
  simp [Pi.inf_apply]

theorem flat_sup (X Y : I → Fin m → Bool) : flat (X ⊔ Y) = flat X ∪ flat Y := by
  ext ⟨e,i⟩
  simp [Pi.sup_apply]

theorem flat_prod (w : I → ℝ) (X : I → Fin m → Bool) :
    (∏ z ∈ flat X, w z.1) = ∏ i, ∏ e ∈ mask (layer X i), w e := by
  change (∏ z ∈ univ.filter (fun z : I × Fin m => X z.1 z.2 = true), w z.1) =
    ∏ i, ∏ e ∈ univ.filter (fun e => down (X e) i = true), w e
  simp only [prod_filter,Fintype.prod_prod_type]
  rw [prod_comm (s:=univ) (t:=(univ : Finset I))]
  exact prod_congr rfl fun e _ =>
    column_prod (fun a => if a then w e else 1) (sorted_count (X e)).symm

end
end Bethe.Graph.Span
