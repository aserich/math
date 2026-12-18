module
public import UE.Complete

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

open Function

variable {J A : Type} [DecidableEq J]

def switch (j : J) : (J → A) × A ≃ (J → A) × A where
  toFun z := (update z.1 j z.2,z.1 j)
  invFun z := (update z.1 j z.2,z.1 j)
  left_inv := by rintro ⟨x,a⟩; simp
  right_inv := by rintro ⟨x,a⟩; simp

variable [Fintype A] [Fintype J] [Nonempty A]

theorem cancelSlot {P : (J → A) → Prop} [DecidablePred P] (h : Complete P)
    (j : J) (f : (J → A) → ℝ) (hf : ∀ x a, f (update x j a) = f x) :
    ∑ x, delta P x * f x = 0 := by
  let g (z : (J → A) × A) := delta P z.1 * f z.1
  have ht := (switch (A := A) j).sum_comp g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at ht
  change (∑ x, ∑ a, delta P (update x j a) * f (update x j a)) =
      ∑ x, ∑ _a : A, delta P x * f x at ht
  simp_rw [hf, ← Finset.sum_mul, zeroSlot h j, zero_mul, sum_const_zero, sum_const,
    card_univ, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left
    (Nat.cast_pos.mpr (Fintype.card_pos (α := A))).ne'

def partCost (h : A → ℝ) (s : Finset J) (i : J) (a : A) :=
  h a - if i ∈ s then (Fintype.card A : ℝ)⁻¹ else 0

theorem shiftOne {P : (J → A) → Prop} [DecidablePred P] (h : Complete P)
    (p : A → ℝ) (j : J) (s : Finset J) (hj : j ∉ s) :
    (∑ x, delta P x * ∏ i, partCost p (insert j s) i (x i)) =
      ∑ x, delta P x * ∏ i, partCost p s i (x i) := by
  let f (x : J → A) := (∏ i ∈ univ.erase j, partCost p s i (x i)) * (Fintype.card A : ℝ)⁻¹
  have hf : ∀ x a, f (update x j a) = f x := by
    intro x a
    unfold f
    congr 1
    exact Finset.prod_congr rfl (fun i hi => by rw [update_of_ne (mem_erase.mp hi).1])
  have he : ∀ x : J → A, (∏ i, partCost p (insert j s) i (x i)) =
      (∏ i, partCost p s i (x i)) - f x := by
    intro x
    have hh : (∏ i ∈ univ.erase j, partCost p (insert j s) i (x i)) =
        ∏ i ∈ univ.erase j, partCost p s i (x i) := by
      exact Finset.prod_congr rfl fun i hi => by simp [partCost,(mem_erase.mp hi).1]
    rw [← prod_erase_mul univ (fun i => partCost p (insert j s) i (x i)) (mem_univ j),
        ← prod_erase_mul univ (fun i => partCost p s i (x i)) (mem_univ j), hh]
    simp [f,partCost,hj,mul_sub]
  simp_rw [he, mul_sub, sum_sub_distrib, cancelSlot h j f hf, sub_zero]

theorem centerAll {P : (J → A) → Prop} [DecidablePred P] (h : Complete P)
    (p : A → ℝ) :
    (∑ x, delta P x * ∏ i, p (x i)) =
      ∑ x, delta P x * ∏ i, (p (x i) - (Fintype.card A : ℝ)⁻¹) := by
  have hh (s : Finset J) : (∑ x, delta P x * ∏ i, partCost p s i (x i)) =
      ∑ x, delta P x * ∏ i, p (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [partCost]
    | @insert j s hj ih => exact (shiftOne h p j s hj).trans ih
  simpa [partCost] using (hh univ).symm

end
end UE

