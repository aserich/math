module

public import MultiView.Recovery
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Select a single affine piece of each observed term. All items have
one of three slopes. The number of choices depends only on the local set. -/

namespace MultiView.Three
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def block (A B D : ℝ) (k : Fin 3) := match k.val with
  | 0 => A
  | 1 => B
  | _ => D

def raw (S : Tables I) (p : Item I) :=
  block (S.ab p.2.1 p.2.2) (S.ac p.2.1 p.2.2) (S.bc p.2.1 p.2.2) p.1

def energy (A B D : ℝ) (p : Item I) := block A B D p.1

def diagonalCost (S : Tables I) (A B D : ℝ) (p : Item I) :=
  if p.2.1 = p.2.2 then down (energy A B D p) (raw S p) else 0

def itemsIn (U : Finset I) : Finset (Item I) := univ ×ˢ (U ×ˢ U)

omit [Fintype I] in
@[simp] theorem mem_itemsIn (U : Finset I) (p : Item I) :
    p ∈ itemsIn U ↔ ends p ⊆ U := by
  simp [itemsIn, ends, insert_subset_iff, singleton_subset_iff]

theorem evidence_decomp (S : Tables I) (A B D : ℝ) (U : Finset I) :
    evidence S A B D U = ∑ p ∈ itemsIn U,
      (falseWeight (transformed S A B D) p + diagonalCost S A B D p) := by
  unfold evidence
  rw [sum_add_distrib]
  congr 1
  · rw [← sum_filter]
    have h : univ.filter (fun p : Item I => ends p ⊆ U) = itemsIn U := by
      ext p
      simp
    rw [h]
  · unfold itemsIn
    rw [sum_product, Fin.sum_univ_three]
    simp only [sum_product, diagonalCost]
    simp [sum_ite_eq, energy, raw, block, fluctuation, sum_add_distrib]

def center (A B D : ℝ) (p : Item I) : ℝ :=
  if p.2.1 = p.2.2 then energy A B D p else 0

def affine (S : Tables I) (A B D : ℝ) (p : Item I) (a : ℝ) : ℝ :=
  a * (raw S p - center A B D p) - a^2 * energy A B D p / 2

def slope (p : Item I) (k : Fin 3) : ℝ :=
  if p.2.1 = p.2.2 then block 0 (-1/2) (-1/3) k else block 0 (1/2) (2/3) k

omit [Fintype I] in
theorem slope_small (p : Item I) (k : Fin 3) : |slope p k| ≤ 1 := by
  unfold slope
  split <;> fin_cases k <;> norm_num [block]

omit [Fintype I] in
theorem select_item (S : Tables I) (A B D : ℝ) (p : Item I) :
    ∃ k, falseWeight (transformed S A B D) p + diagonalCost S A B D p =
      affine S A B D p (slope p k) := by
  have hf : falseWeight (transformed S A B D) p =
      if p.2.1 = p.2.2 then 0 else score (energy A B D p) (raw S p) := by
    rcases p with ⟨k,i,j⟩
    fin_cases k <;> rfl
  rw [hf]
  by_cases h : p.2.1 = p.2.2
  · simp only [h, ite_true, diagonalCost, zero_add, affine, slope, center]
    generalize energy A B D p = x
    generalize raw S p = y
    unfold down
    rcases le_total ((x-y)/2-x/8) ((x-y)/3-x/18) with hl | hl
    · rw [max_eq_right hl]
      rcases le_total 0 ((x-y)/3-x/18) with hh | hh
      · exact ⟨2, by rw [max_eq_right hh]; norm_num [block]; ring⟩
      · exact ⟨0, by rw [max_eq_left hh]; norm_num [block]⟩
    · rw [max_eq_left hl]
      rcases le_total 0 ((x-y)/2-x/8) with hh | hh
      · exact ⟨1, by rw [max_eq_right hh]; norm_num [block]; ring⟩
      · exact ⟨0, by rw [max_eq_left hh]; norm_num [block]⟩
  · simp only [h, ite_false, diagonalCost, add_zero, affine, slope, center]
    generalize energy A B D p = x
    generalize raw S p = y
    unfold score
    rcases le_total (y/2-x/8) (2*y/3-2*x/9) with hl | hl
    · rw [max_eq_right hl]
      rcases le_total 0 (2*y/3-2*x/9) with hh | hh
      · exact ⟨2, by rw [max_eq_right hh]; norm_num [block]; ring⟩
      · exact ⟨0, by rw [max_eq_left hh]; norm_num [block]⟩
    · rw [max_eq_left hl]
      rcases le_total 0 (y/2-x/8) with hh | hh
      · exact ⟨1, by rw [max_eq_right hh]; norm_num [block]; ring⟩
      · exact ⟨0, by rw [max_eq_left hh]; norm_num [block]⟩

abbrev Selection (U : Finset I) := ↥(itemsIn U) → Fin 3

omit [Fintype I] in
theorem selection_card (U : Finset I) :
    Fintype.card (Selection U) = 3^(3 * U.card^2) := by
  rw [Fintype.card_fun, Fintype.card_coe]
  simp [itemsIn, pow_two]

def coeff {U : Finset I} (f : Selection U) (p : Item I) : ℝ :=
  if h : p ∈ itemsIn U then slope p (f ⟨p,h⟩) else 0

def testValue (S : Tables I) (A B D : ℝ) (a : Item I → ℝ) : ℝ :=
  ∑ p, affine S A B D p (a p)

theorem select_terms (S : Tables I) (A B D : ℝ) (U : Finset I) :
    ∃ f : Selection U, evidence S A B D U = testValue S A B D (coeff f) := by
  choose k hk using select_item S A B D
  let f : Selection U := fun p => k p.val
  refine ⟨f, ?_⟩
  rw [evidence_decomp, testValue]
  have hi : itemsIn U = univ.filter (fun p => p ∈ itemsIn U) := by ext; simp
  rw [hi, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p ∈ itemsIn U
  · simp only [h, ite_true, coeff, dite_true, f]
    exact hk p
  · simp only [h, ite_false, coeff, dite_false, affine, zero_mul, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, sub_zero]

end
end MultiView.Three
