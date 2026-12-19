module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! An item has a finite endpoint set of arbitrary size. Its weight
contributes on sets containing all its endpoints. -/

namespace Transfer
open Finset
noncomputable section

variable {I P : Type*} [DecidableEq I] [Fintype P]
    (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ)

def mass (U : Finset I) : ℝ := ∑ p, if ends p ⊆ U then w p else 0

def Budget (M : ℕ) : Prop := ∀ U : Finset I, U.card ≤ M → mass ends w U ≤ ∑ i ∈ U, c i

theorem mass_nonneg (hw : ∀ p, 0 ≤ w p) (U : Finset I) : 0 ≤ mass ends w U :=
  sum_nonneg fun p _ => by split <;> simp [hw]

theorem mass_super (hw : ∀ p, 0 ≤ w p) (S T : Finset I) :
    mass ends w S + mass ends w T ≤ mass ends w (S ∪ T) + mass ends w (S ∩ T) := by
  unfold mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases hs : ends p ⊆ S
  · have hu := hs.trans (subset_union_left (s₂ := T))
    have hi : ends p ⊆ S ∩ T ↔ ends p ⊆ T :=
      ⟨fun h => h.trans inter_subset_right,fun h => subset_inter hs h⟩
    simp [hs,hu,hi]
  by_cases ht : ends p ⊆ T
  · have hu := ht.trans (subset_union_right (s₁ := S))
    simp [hs,ht,hu]
  rw [ite_eq_right hs, ite_eq_right ht, add_zero]
  exact add_nonneg (by split <;> simp [hw]) (by split <;> simp [hw])

variable {ends w c} {M K : ℕ}

theorem vertex_nonneg (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c M)
    (hm : 1 ≤ M) (i : I) : 0 ≤ c i := by
  have h := hb {i} (by simpa)
  rw [sum_singleton] at h
  exact (mass_nonneg ends w hw _).trans h

structure Region (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ) (K : ℕ) (i : I) where
  set : Finset I
  mem : i ∈ set
  size : set.card ≤ K
  best : ∀ U : Finset I, i ∈ U → U.card ≤ K →
    mass ends w U - ∑ j ∈ U, c j ≤ mass ends w set - ∑ j ∈ set, c j

theorem regions [Fintype I] (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ)
    (hk : 1 ≤ K) (i : I) : Nonempty (Region ends w c K i) := by
  let pool := univ.filter (fun U : Finset I => i ∈ U ∧ U.card ≤ K)
  have hp : pool.Nonempty := ⟨{i},by simp [pool,hk]⟩
  obtain ⟨A,ha,hs⟩ := exists_max_image pool (fun S => mass ends w S - ∑ j ∈ S, c j) hp
  exact ⟨⟨A,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,
    fun U hu hU => hs U (mem_filter.mpr ⟨mem_univ _,hu,hU⟩)⟩⟩

end
end Transfer

