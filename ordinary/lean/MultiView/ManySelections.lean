module

public import MultiView.ManyRecovery

@[expose] public section

/-! Select one supporting affine function per distinct row pair. -/

namespace MultiView.Many
open Finset
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def diagonalCost (S : Tables V I) (A : Edge V → ℝ) (p : Item V I) :=
  if p.2.1 = p.2.2 then down (Fintype.card V) (A p.1) (S p) else 0

def itemsIn (V : Type*) [Fintype V] [LinearOrder V] (U : Finset I) : Finset (Item V I) :=
  univ ×ˢ (U ×ˢ U)

omit [Fintype I] in
@[simp] theorem mem_itemsIn (U : Finset I) (p : Item V I) :
    p ∈ itemsIn V U ↔ ends p ⊆ U := by
  simp [itemsIn, ends, insert_subset_iff, singleton_subset_iff]

theorem evidence_decomp (S : Tables V I) (A : Edge V → ℝ) (U : Finset I) :
    evidence S A U = ∑ p ∈ itemsIn V U, (falseWeight (transformed S A) p + diagonalCost S A p) := by
  unfold evidence
  rw [sum_add_distrib]
  congr 1
  · rw [← sum_filter]
    have h : univ.filter (fun p : Item V I => ends p ⊆ U) = itemsIn V U := by ext; simp
    rw [h]
  · unfold itemsIn fluctuation
    rw [sum_comm, sum_product]
    apply sum_congr rfl
    intro p _
    rw [sum_product]
    apply sum_congr rfl
    intro i hi
    simp [diagonalCost,hi]

def center (A : Edge V → ℝ) (p : Item V I) := if p.2.1 = p.2.2 then A p.1 else 0

def affine (S : Tables V I) (A : Edge V → ℝ) (p : Item V I) (t : ℝ) :=
  piece (S p - center A p) (A p.1) t

def slope (p : Item V I) (k : Fin (Fintype.card V+1)) : ℝ :=
  if p.2.1 = p.2.2 then rev k else fwd k

omit [Fintype I] in
theorem slope_small (p : Item V I) (k : Fin (Fintype.card V+1)) : |slope p k| ≤ 1 := by
  unfold slope
  split
  · exact rev_le _
  · exact fwd_le _

omit [Fintype I] in
theorem select_item (S : Tables V I) (A : Edge V → ℝ) (p : Item V I) :
    ∃ k, falseWeight (transformed S A) p + diagonalCost S A p =
      affine S A p (slope p k) := by
  by_cases h : p.2.1 = p.2.2
  · obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin (Fintype.card V+1))))
      univ_nonempty (fun k => piece (S p - A p.1) (A p.1) (rev k))
    exact ⟨k, by simpa [h, falseWeight, diagonalCost, affine, center, slope, down] using hk⟩
  · obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin (Fintype.card V+1))))
      univ_nonempty (fun k => piece (S p) (A p.1) (fwd k))
    exact ⟨k, by simpa [h, falseWeight, diagonalCost, affine, center, slope, transformed, score] using hk⟩

abbrev Selection (V : Type*) [Fintype V] [LinearOrder V] (U : Finset I) :=
  ↥(itemsIn V U) → Fin (Fintype.card V+1)

omit [Fintype I] in
theorem selection_card (V : Type*) [Fintype V] [LinearOrder V] (U : Finset I) :
    Fintype.card (Selection V U) = (Fintype.card V+1)^(Fintype.card (Edge V)*U.card^2) := by
  rw [Fintype.card_fun, Fintype.card_coe]
  simp [itemsIn, pow_two]

def coeff {U : Finset I} (f : Selection V U) (p : Item V I) : ℝ :=
  if h : p ∈ itemsIn V U then slope p (f ⟨p,h⟩) else 0

def testValue (S : Tables V I) (A : Edge V → ℝ) (a : Item V I → ℝ) : ℝ :=
  ∑ p, affine S A p (a p)

theorem select_terms (S : Tables V I) (A : Edge V → ℝ) (U : Finset I) :
    ∃ f : Selection V U, evidence S A U = testValue S A (coeff f) := by
  choose k hk using select_item S A
  let f : Selection V U := fun p => k p.val
  refine ⟨f, ?_⟩
  rw [evidence_decomp, testValue]
  have hi : itemsIn V U = univ.filter (fun p => p ∈ itemsIn V U) := by ext; simp
  rw [hi, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p ∈ itemsIn V U
  · simp only [h, ite_true, coeff, dite_true, f]
    exact hk p
  · simp [h, coeff, affine, piece]

end
end MultiView.Many
