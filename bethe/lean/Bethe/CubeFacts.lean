module
public import Bethe.Ruozzi

@[expose] public section
namespace Bethe.Cube
noncomputable section
open Real Finset
open scoped Classical

variable {I A B : Type} [Fintype A] [Fintype B] [DistribLattice A] [DistribLattice B]

theorem association {F f g : A → ℝ} (h : 0 ≤ F) (hl : LSM F)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ x, F x * f x) * ∑ x, F x * g x ≤ (∑ x, F x) * ∑ x, F x * (f x * g x) := by
  cases isEmpty_or_nonempty A with
  | inl ha => simp
  | inr ha =>
    obtain ⟨a,_,he⟩ := exists_min_image univ f univ_nonempty
    obtain ⟨b,_,hk⟩ := exists_min_image univ g univ_nonempty
    have hh := fkg (fun x => f x-f a) (fun x => g x-g b) F h
      (fun x => sub_nonneg.mpr (he x (mem_univ _))) (fun x => sub_nonneg.mpr (hk x (mem_univ _)))
      (fun _ _ h => sub_le_sub (hf h) le_rfl) (fun _ _ h => sub_le_sub (hg h) le_rfl) hl
    have hid (x : A) : F x * ((f x-f a)*(g x-g b)) =
        F x*(f x*g x) - F x*f x*g b - F x*g x*f a + F x*(f a*g b) := by ring
    simp only [hid] at hh
    simp only [mul_sub,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul] at hh
    linarith only [hh]

omit [Fintype A] in
theorem summed {F : A × B → ℝ} (h : 0 ≤ F) (hl : LSM F) :
    LSM (fun a => ∑ b, F (a,b)) := by
  intro x y
  exact four_functions_theorem_univ _ _ _ _ (fun _ => h _) (fun _ => h _) (fun _ => h _)
    (fun _ => h _) (fun _ _ => hl _ _)

omit [Fintype A] [Fintype B] in
theorem pinned {F : A × B → ℝ} (hl : LSM F) (b : B) : LSM (fun a => F (a,b)) := by
  intro x y
  simpa only [Prod.mk_inf_mk,Prod.mk_sup_mk,inf_idem,sup_idem] using hl (x,b) (y,b)

variable [DecidableEq I] {F : Finset I → ℝ}

def OddsIncrease (F : Finset I → ℝ) :=
  ∀ (s t : Finset I) (i : I), s ⊆ t → i ∉ t → F (insert i s)/F s ≤ F (insert i t)/F t

theorem odds_iff (hp : ∀ s, 0 < F s) : LSM F ↔ OddsIncrease F := by
  constructor
  · intro h s t i hs hi
    have hh := h (insert i s) t
    have he : insert i s ⊓ t = s := by
      rw [insert_inter_of_notMem hi,inter_eq_left.mpr hs]
    have hg : insert i s ⊔ t = insert i t := by
      rw [insert_union,union_eq_right.mpr hs]
    rw [he,hg,mul_comm (F s)] at hh
    exact (div_le_div_iff₀ (hp _) (hp _)).mpr hh
  intro h a b
  have he (s : Finset I) (hs : s ⊆ b) (D : Finset I) (hd : Disjoint D b) :
      F (D ∪ s) * F b ≤ F s * F (D ∪ b) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i d hi ih =>
      rw [disjoint_insert_left] at hd
      have hh := h _ _ i (union_subset_union (Subset.refl d) hs) (by simp [hi,hd.1])
      have h1 := mul_le_mul (ih hd.2) hh (div_pos (hp _) (hp _)).le
        (mul_pos (hp _) (hp _)).le
      rw [insert_union,insert_union]
      have h2 := hp (d ∪ s)
      have h3 := hp (d ∪ b)
      field_simp at h1
      linarith only [h1]
  have hh := he (a ∩ b) inter_subset_right (a \ b) sdiff_disjoint
  rw [show a \ b ∪ a ∩ b = a by ext;simp,show a \ b ∪ b = a ∪ b by ext;simp] at hh
  exact hh

end
end Bethe.Cube
