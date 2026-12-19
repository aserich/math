module

public import RowLP.Gap
public import MultiView.ManySelections

@[expose] public section

/-! Realize the new local evidence as one of finitely many of the
centered quadratic tests already controlled by the Gaussian estimate. -/

namespace RowLP
open Transfer
open Finset MultiView.Many
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I] (N : ℕ)

def diagonalCost (N : ℕ) (S : Tables V I) (A : Edge V → ℝ) (p : Item V I) :=
  if p.2.1 = p.2.2 then dropCost (Fintype.card V) N (A p.1) (S p) else 0

theorem expand_evidence (S : Tables V I) (A : Edge V → ℝ) (U : Finset I) :
    evidence N S A U = ∑ p ∈ itemsIn V U, (charge N S A p + diagonalCost N S A p) := by
  unfold evidence mass
  rw [sum_add_distrib]
  congr 1
  · rw [← sum_filter]
    have h : univ.filter (fun p : Item V I => ends p ⊆ U) = itemsIn V U := by ext; simp
    rw [h]
  · unfold itemsIn fluct
    rw [sum_comm, sum_product]
    apply sum_congr rfl
    intro p _
    rw [sum_product]
    apply sum_congr rfl
    intro i hi
    simp [diagonalCost,hi]

def gridSlope (N : ℕ) (p : Item V I) (k : Fin (Fintype.card V*N+1)) : ℝ :=
  if p.2.1 = p.2.2 then revGrid N k else fwd k

omit [Fintype I] in
theorem gridSlope_small (p : Item V I) (k : Fin (Fintype.card V*N+1)) : |gridSlope N p k| ≤ 1 := by
  unfold gridSlope
  split
  · exact revGrid_le _ _
  · exact fwd_le _

omit [Fintype I] in
theorem attained (S : Tables V I) (A : Edge V → ℝ) (p : Item V I) :
    ∃ k, charge N S A p + diagonalCost N S A p =
      affine S A p (gridSlope N p k) := by
  by_cases h : p.2.1 = p.2.2
  · obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin (Fintype.card V*N+1))))
      univ_nonempty (fun k => piece (S p - A p.1) (A p.1) (revGrid N k))
    exact ⟨k, by simpa [h, charge, diagonalCost, affine, center, gridSlope, dropCost] using hk⟩
  · obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin (Fintype.card V*N+1))))
      univ_nonempty (fun k => piece (S p) (A p.1) (fwd k))
    exact ⟨k, by simpa [h, charge, diagonalCost, affine, center, gridSlope, score] using hk⟩

abbrev GridSelection (N : ℕ) (V : Type*) [Fintype V] [LinearOrder V] (U : Finset I) :=
  ↥(itemsIn V U) → Fin (Fintype.card V*N+1)

omit [Fintype I] in
theorem grid_count (V : Type*) [Fintype V] [LinearOrder V] (U : Finset I) :
    Fintype.card (GridSelection N V U) = (Fintype.card V*N+1)^(Fintype.card (Edge V)*U.card^2) := by
  rw [Fintype.card_fun, Fintype.card_coe]
  simp [itemsIn, pow_two]

def gridCoeff (N : ℕ) {U : Finset I} (f : GridSelection N V U) (p : Item V I) : ℝ :=
  if h : p ∈ itemsIn V U then gridSlope N p (f ⟨p,h⟩) else 0

theorem attained_all (S : Tables V I) (A : Edge V → ℝ) (U : Finset I) :
    ∃ f : GridSelection N V U, evidence N S A U = testValue S A (gridCoeff N f) := by
  choose k hk using attained N S A
  let f : GridSelection N V U := fun p => k p.val
  refine ⟨f, ?_⟩
  rw [expand_evidence, testValue]
  have hi : itemsIn V U = univ.filter (fun p => p ∈ itemsIn V U) := by ext; simp
  rw [hi, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p ∈ itemsIn V U
  · simp only [h, ite_true, gridCoeff, dite_true, f]
    exact hk p
  · simp [h, gridCoeff, affine, piece]

end
end RowLP
