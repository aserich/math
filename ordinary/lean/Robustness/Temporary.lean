module
public import Robustness.Residual

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! During the enlargement of U each unpaid root reserves full payment
on items crossing U. Such an item has only one possible payer in U. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}
    (s : ∀ i, Charge ends w c K i)
variable {U A R J S : Finset I}

def reserve (U R : Finset I) (p : P) :=
  if ends p ⊆ U then w p else w p - ∑ j ∈ R, (s j).plan.pay p

def potential (U A R : Finset I) := gap ends (reserve s U R) c A

theorem reserve_nn (pair : Pairs ends w) (hw : ∀ p, 0 ≤ w p) (hr : R ⊆ U) (p : P) :
    0 ≤ reserve s U R p := by
  unfold reserve
  split
  · exact hw _
  · next h =>
    apply sub_nonneg.mpr
    by_cases hit : ∃ i ∈ R, 0 < (s i).plan.pay p
    · obtain ⟨i,hi,hp⟩ := hit
      rw [sum_eq_single_of_mem i hi]
      · exact (s i).plan.bounded p
      intro j hj ne
      apply le_antisymm _ ((s j).plan.nn p)
      apply not_lt.mp
      intro hjp
      have sub : ({j,i} : Finset I) ⊆ ends p :=
        insert_subset ((s j).plan.site p hjp).1 (singleton_subset_iff.mpr ((s i).plan.site p hp).1)
      have e : ({j,i} : Finset I) = ends p :=
        eq_of_subset_of_card_le sub (by rw [pair p (hp.trans_le ((s i).plan.bounded p)),card_pair ne])
      apply h
      rw [← e]
      exact insert_subset (hr hj) (singleton_subset_iff.mpr (hr hi))
    · exact (sum_nonpos fun j hj => not_lt.mp fun ht => hit ⟨j,hj,ht⟩).trans (hw p)

theorem reserve_disjoint (U : Finset I) (hd : ∀ j ∈ J, j ∉ S) :
    mass ends (reserve s U J) S = mass ends w S := by
  apply sum_congr rfl
  intro p _
  split
  · next h =>
    have he : ∑ j ∈ J, (s j).plan.pay p = 0 := by
      exact sum_eq_zero fun j hj => le_antisymm (not_lt.mp fun ht =>
        hd j hj (h ((s j).plan.site p ht).1)) ((s j).plan.nn p)
    simp [reserve,he]
  · rfl

theorem potential_base (U R : Finset I) : potential s U U R = gap ends w c U := by
  unfold potential gap
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases hp : ends p ⊆ U <;> simp [reserve,hp]

theorem potential_end (U A : Finset I) : potential s U A ∅ = gap ends w c A := by
  have e : reserve s U ∅ = w := by funext p;simp [reserve]
  rw [potential,e]

theorem potential_remove (ha : U ⊆ A) (hi : i ∈ R) (hj : J ⊆ R) (hn : i ∉ J) :
    potential s U A R + (mass ends (s i).plan.pay A - mass ends (s i).plan.pay U)
      ≤ potential s U A J := by
  suffices he : mass ends (reserve s U R) A +
      (mass ends (s i).plan.pay A - mass ends (s i).plan.pay U) ≤ mass ends (reserve s U J) A from by
    unfold potential gap
    linarith only [he]
  unfold mass
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hh : (s i).plan.pay p + ∑ j ∈ J, (s j).plan.pay p ≤ ∑ j ∈ R, (s j).plan.pay p := by
    rw [← sum_insert hn (f:=fun j => (s j).plan.pay p)]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset hi hj) (fun j _ _ => (s j).plan.nn p)
  by_cases h : ends p ⊆ U
  · simp [reserve,h,h.trans ha]
  · by_cases hp : ends p ⊆ A
    · simp only [reserve,h,hp,ite_false,ite_true]
      linarith only [hh]
    · simp [h,hp]

end
end Transfer.Short
