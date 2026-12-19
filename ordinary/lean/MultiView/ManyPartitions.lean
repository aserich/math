module

public import MultiView.Tree
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! Finite partitions of a fixed set of views and their cut accounting. -/

namespace MultiView.Many
open Finset
noncomputable section

abbrev Part (V : Type*) := Finset (Finset V)

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Every view belongs to exactly one nonempty block. -/
structure Split (P : Part V) : Prop where
  inhabited : ∀ B ∈ P, B.Nonempty
  covers : ∀ a : V, ∃ B ∈ P, a ∈ B
  unique : ∀ B ∈ P, ∀ C ∈ P, ∀ a ∈ B, a ∈ C → B = C

variable {P : Part V}

omit [Fintype V] [LinearOrder V] in
theorem Split.disjoint (h : Split P) {B C : Finset V} (hb : B ∈ P) (hc : C ∈ P)
    (hne : B ≠ C) : Disjoint B C :=
  disjoint_left.mpr fun a ha ha' => hne (h.unique B hb C hc a ha ha')

omit [Fintype V] in
theorem Split.one (h : Split P) (v : V) :
    (∑ B ∈ P, if v ∈ B then (1:ℝ) else 0) = 1 := by
  obtain ⟨B,hB,hv⟩ := h.covers v
  rw [sum_eq_single_of_mem B hB]
  · simp [hv]
  · intro C hc hne
    exact ite_eq_right (fun h' => hne (h.unique C hc B hB v h' hv))

theorem Split.size (h : Split P) : P.card ≤ Fintype.card V := by
  have hx : (P.card : ℝ) ≤ ∑ B ∈ P, ∑ v : V, if v ∈ B then (1:ℝ) else 0 := by
    calc
      _ = ∑ _B ∈ P, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro B hb
        simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (card_pos.mpr (h.inhabited B hb))
  rw [sum_comm] at hx
  simpa [h.one] using hx

omit [LinearOrder V] in
theorem Split.trivial (h : Split P) (hu : (univ : Finset V) ∈ P) : P = {univ} := by
  ext B
  rw [mem_singleton]
  constructor
  · intro hb
    obtain ⟨v,hv⟩ := h.inhabited B hb
    exact h.unique _ hb _ hu v hv (mem_univ _)
  · rintro rfl
    exact hu

theorem Split.at_least_two (h : Split P) (a : V) (hu : (univ : Finset V) ∉ P) :
    2 ≤ P.card := by
  obtain ⟨B,hb,ha⟩ := h.covers a
  have hn : B ≠ univ := fun e => hu (e ▸ hb)
  obtain ⟨b,hb'⟩ : ∃ v, v ∉ B := by
    by_contra! hall
    exact hn (eq_univ_iff_forall.mpr hall)
  obtain ⟨C,hc,hc'⟩ := h.covers b
  exact one_lt_card.mpr ⟨B,hb,C,hc,fun e => hb' (e.symm ▸ hc')⟩

abbrev Edge (V : Type*) [LinearOrder V] := {p : V × V // p.1 < p.2}

def inside (W : Edge V → ℝ) (B : Finset V) : ℝ :=
  ∑ p, if p.val.1 ∈ B ∧ p.val.2 ∈ B then W p else 0

def boundary (W : Edge V → ℝ) (B : Finset V) : ℝ :=
  ∑ p, if (p.val.1 ∈ B ∧ p.val.2 ∉ B) ∨ (p.val.2 ∈ B ∧ p.val.1 ∉ B) then W p else 0

/-- Across the blocks, each separated edge appears in exactly two cuts. -/
theorem Split.twice (h : Split P) (W : Edge V → ℝ) :
    ∑ B ∈ P, boundary W B = 2 * ((∑ p, W p) - ∑ B ∈ P, inside W B) := by
  unfold boundary inside
  rw [sum_comm, sum_comm (s := P), ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro p _
  have eq (B : Finset V) :
      (if (p.val.1 ∈ B ∧ p.val.2 ∉ B) ∨ (p.val.2 ∈ B ∧ p.val.1 ∉ B) then W p else 0) =
      ((if p.val.1 ∈ B then (1:ℝ) else 0) + (if p.val.2 ∈ B then 1 else 0))*W p -
        2*(if p.val.1 ∈ B ∧ p.val.2 ∈ B then W p else 0) := by
    by_cases ha : p.val.1 ∈ B <;> by_cases hb : p.val.2 ∈ B <;> simp [ha,hb]
    ring
  simp_rw [eq]
  rw [sum_sub_distrib, ← sum_mul, sum_add_distrib, h.one, h.one, ← mul_sum]
  ring

end
end MultiView.Many
