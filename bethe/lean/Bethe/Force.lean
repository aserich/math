module
public import Bethe.Pinned

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

theorem raw_lsm (H A B : Finset G.E) :
    M.raw H A * M.raw H B ≤ M.raw H (A ∩ B) * M.raw H (A ∪ B) := by
  have hw : 0 ≤ (fun _ : G.E => (1:ℝ)) := fun _ => zero_le_one
  have h := weight_lsm M.hc M.hb hw (A ∪ H) (B ∪ H)
  have hi : (A ∪ H) ∩ (B ∪ H) = (A ∩ B) ∪ H := by ext; simp; tauto
  have hu : (A ∪ H) ∪ (B ∪ H) = (A ∪ B) ∪ H := by ext; simp
  simp only [weight,prod_const_one,one_mul,hi,hu] at h
  have ht : 0 ≤ (∏ e ∈ A, M.w e) * ∏ e ∈ B, M.w e :=
    mul_nonneg (prod_nonneg fun _ _ => M.hw _) (prod_nonneg fun _ _ => M.hw _)
  unfold raw
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ e ∈ A ∩ B, M.w e),mul_comm
    (∏ e ∈ A ∩ B, M.w e),Finset.prod_union_inter]
  exact mul_le_mul_of_nonneg_left h ht

theorem free_lsm (F H A B : Finset G.E) :
    M.free F H A * M.free F H B ≤ M.free F H (A ⊓ B) * M.free F H (A ⊔ B) := by
  by_cases ha : A ⊆ F
  · by_cases hb : B ⊆ F
    · change M.restricted F H A / _ * (M.restricted F H B / _) ≤
        M.restricted F H (A ⊓ B) / _ * (M.restricted F H (A ⊔ B) / _)
      have hi : (A ⊓ B) ⊆ F := Subset.trans inter_subset_left ha
      have hu : A ⊔ B ⊆ F := union_subset ha hb
      simp only [restricted,ite_eq_left ha,ite_eq_left hb,ite_eq_left hi,ite_eq_left hu,div_mul_div_comm]
      exact div_le_div_of_nonneg_right (M.raw_lsm H _ _) (mul_self_nonneg _)
    rw [show M.free F H B = 0 by simp [free,restricted,hb],mul_zero]
    exact mul_nonneg ((M.free _ _).nn _) ((M.free _ _).nn _)
  rw [show M.free F H A = 0 by simp [free,restricted,ha],zero_mul]
  exact mul_nonneg ((M.free _ _).nn _) ((M.free _ _).nn _)

theorem law_assoc (F H : Finset G.E) {p q : Finset G.E → ℝ}
    (hp : Monotone p) (hq : Monotone q) (hp₀ : 0 ≤ p) :
    (M.law F H).E p * (M.law F H).E q ≤ (M.law F H).E (fun A => p A*q A) := by
  let r (A : Finset G.E) := A ∪ H
  have hr : Monotone r := fun _ _ h => union_subset_union h (Subset.refl _)
  let g (A : Finset G.E) := q A - q ∅
  have hg : Monotone g := fun _ _ h => sub_le_sub (hq h) le_rfl
  have H' := fkg (p ∘ r) (g ∘ r) (M.free F H) (M.free _ _).nn
    (fun i => hp₀ (r i)) (fun _ => sub_nonneg.mpr (hq (empty_subset _)))
    (hp.comp hr) (hg.comp hr) (M.free_lsm F H)
  rw [Dist.one,one_mul] at H'
  have hs : (M.law F H).E p * (M.law F H).E g ≤ (M.law F H).E (fun A => p A*g A) := by
    simp only [law,Dist.image_E];exact H'
  simp only [g,mul_sub,Dist.sub,Dist.const,Dist.right] at hs
  linarith only [hs]

def factor (e : G.E) (A : Finset G.E) := G.ratio M.c M.b A e

theorem fac_bound (e : G.E) (A : Finset G.E) : Allowed M.c (M.factor e A) :=
  ratio_allowed M.hc M.hb A e

theorem fac_mean (e : G.E) (F H : Finset G.E) : Allowed M.c ((M.law F H).E (M.factor e)) :=
  (M.law F H).bounds (M.fac_bound e)

theorem pin_E (e : G.E) (F H : Finset G.E) (p : Finset G.E → ℝ) :
    (M.law F (insert e H)).E p * M.part F (insert e H) =
    (M.law F H).E (fun A => M.factor e A * p (insert e A)) * M.part F H := by
  rw [law_E,law_E]
  exact sum_congr rfl fun A _ => by rw [raw_pin,mul_assoc,union_insert,factor]

theorem pin_part (e : G.E) (F H : Finset G.E) :
    M.part F (insert e H) = (M.law F H).E (M.factor e) * M.part F H := by
  simpa using M.pin_E e F H (fun _ => 1)

theorem pin_change (e : G.E) (F H : Finset G.E) (p : Finset G.E → ℝ) :
    (M.law F H).E (M.factor e) * (M.law F (insert e H)).E p =
    (M.law F H).E (fun A => M.factor e A * p (insert e A)) := by
  apply mul_right_cancel₀ (M.part_pos F H).ne'
  rw [← pin_E,mul_right_comm,← pin_part,mul_comm]

theorem pin_mono (e : G.E) (F H : Finset G.E) {p : Finset G.E → ℝ} (hp : Monotone p) :
    (M.law F H).E p ≤ (M.law F (insert e H)).E p := by
  apply le_of_mul_le_mul_left _ ((M.fac_mean e F H).pos M.hc)
  rw [pin_change]
  have hm : Monotone (M.factor e) := fun _ _ => ratio_mono M.hc M.hb _
  have hn : 0 ≤ M.factor e := fun _ => ((M.fac_bound _ _).pos M.hc).le
  exact (M.law_assoc F H hm hp hn).trans ((M.law F H).mono fun A =>
    mul_le_mul_of_nonneg_left (hp (subset_insert ..)) (hn _))

theorem pin_subset (F : Finset G.E) (h : A ⊆ B) {p : Finset G.E → ℝ} (hp : Monotone p) :
    (M.law F A).E p ≤ (M.law F B).E p := by
  suffices ∀ D, (M.law F A).E p ≤ (M.law F (D ∪ A)).E p by
    simpa [union_eq_left.mpr h] using this B
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    rw [insert_union]
    exact ih.trans (M.pin_mono e _ _ hp)

theorem free_mono (H : Finset G.E) (he : e ∉ F) {p : Finset G.E → ℝ} (hp : Monotone p) :
    (M.law F H).E p ≤ (M.law (insert e F) H).E p := by
  rw [M.split_E H he]
  have hh := mul_le_mul_of_nonneg_left (M.pin_mono e F H hp) (M.chance_unit H he).1
  linarith only [hh]

theorem free_subset (H : Finset G.E) (h : A ⊆ B) {p : Finset G.E → ℝ} (hp : Monotone p) :
    (M.law A H).E p ≤ (M.law B H).E p := by
  suffices ∀ D, (M.law A H).E p ≤ (M.law (D ∪ A) H).E p by
    simpa [union_eq_left.mpr h] using this B
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    rw [insert_union]
    by_cases he : e ∈ D ∪ A
    · rwa [insert_eq_of_mem he]
    exact ih.trans (M.free_mono _ he hp)

end
end Bethe.Model
