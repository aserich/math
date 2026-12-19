module

public import MultiView.Basic

@[expose] public section

/-!
Counting repeated observations in layers. This replaces the informal
fractional max-flow step with an integer multiplicity argument.
-/

namespace MultiView
open Finset
noncomputable section

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I]

/-- A local inequality on each small set of objects. Each item of evidence
is counted once even when many tuples among these objects contain it. -/
def LocalBudget (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ) (M : ℕ) : Prop :=
  ∀ U : Finset I, U.card ≤ M →
    (∑ p, if ends p ⊆ U then w p else 0) ≤ ∑ i ∈ U, c i

private theorem layers_one (x : ℝ) (n M : ℕ) (le : n ≤ M) :
    (n : ℝ) * x = ∑ k ∈ range M, if k < n then x else 0 := by
  have h : (range M).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun hk => lt_of_lt_of_le hk le)
  rw [← sum_filter, h, sum_const, card_range, nsmul_eq_mul]

theorem multiplicity_sum {X : Type*} [Fintype X] {M : ℕ}
    (v : X → ℕ) (a : X → ℝ) (hv : ∀ i, v i ≤ M) :
    (∑ i, (v i : ℝ) * a i) = ∑ k ∈ range M, ∑ i, if k < v i then a i else 0 := by
  rw [sum_comm (s := range M)]
  exact sum_congr rfl fun i _ => layers_one (a i) (v i) M (hv i)

/-- Each evidence multiplicity is at most the multiplicity of each of its
endpoints. Apply the local inequality separately to every positive layer. -/
theorem LocalBudget.layers {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {M : ℕ}
    (h : LocalBudget ends w c M) (hw : ∀ p, 0 ≤ w p)
    (hne : ∀ p, (ends p).Nonempty)
    (v : I → ℕ) (m : P → ℕ) (size : ∑ i, v i ≤ M)
    (inc : ∀ p i, i ∈ ends p → m p ≤ v i) :
    (∑ p, (m p : ℝ) * w p) ≤ ∑ i, (v i : ℝ) * c i := by
  have hv : ∀ i, v i ≤ M := fun i =>
    le_trans (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)) size
  have hm : ∀ p, m p ≤ M := by
    intro p
    obtain ⟨i, hi⟩ := hne p
    exact le_trans (inc p i hi) (hv i)
  rw [multiplicity_sum m w hm, multiplicity_sum v c hv]
  refine sum_le_sum fun k _ => ?_
  let U := univ.filter (fun i : I => k < v i)
  have hsize : U.card ≤ M := by
    unfold U
    rw [card_eq_sum_ones, sum_filter]
    refine le_trans (sum_le_sum (g := v) fun i _ => ?_) size
    split <;> omega
  have hloc := h U hsize
  rw [sum_filter] at hloc
  refine le_trans (sum_le_sum (s := (univ : Finset P)) fun p _ => ?_) hloc
  by_cases hp : k < m p
  · have hsub : ends p ⊆ U := fun i hi =>
      mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hp (inc p i hi)⟩
    rw [ite_eq_left hp, ite_eq_left hsub]
  · rw [ite_eq_right hp]
    split
    · exact hw p
    · exact le_rfl

end
end MultiView
