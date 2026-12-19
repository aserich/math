module

public import Transfer.Payment
public import Transfer.Colors

@[expose] public section

namespace Transfer
open Finset
noncomputable section
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ}

/-- J consists of compatible roots. Their regions may overlap. -/
structure Round (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ) (K : ℕ) where
  plans : ∀ i, Payment ends w c K i
  J : Finset I
  compatible : ∀ i ∈ J, ∀ j ∈ J, j ∈ (plans i).set → j = i

namespace Round
variable (s : Round ends w c K)

def bill (i : I) := ∑ p, (s.plans i).pay p
def residual (p : P) := w p - ∑ i ∈ s.J, (s.plans i).pay p
def remaining (i : I) := c i - if i ∈ s.J then s.bill i else 0

theorem bill_nn (i : I) : 0 ≤ s.bill i := sum_nonneg fun _ _ => (s.plans i).nn _

theorem within {i : I} (hi : i ∈ s.J) {p : P} (hp : ends p ⊆ (s.plans i).set) :
    s.residual p = w p - (s.plans i).pay p := by
  unfold residual
  rw [sum_eq_single_of_mem i hi]
  intro j hj hn
  apply le_antisymm _ ((s.plans j).nn p)
  exact not_lt.mp fun h => hn (s.compatible i hi j hj (hp ((s.plans j).site p h).1))

theorem nonneg (hw : ∀ p, 0 ≤ w p) (p : P) : 0 ≤ s.residual p := by
  by_cases h : ∃ i ∈ s.J, 0 < (s.plans i).pay p
  · obtain ⟨i,hi,hp⟩ := h
    rw [s.within hi ((s.plans i).site p hp).2]
    exact sub_nonneg.mpr ((s.plans i).bounded p)
  push Not at h
  unfold residual
  exact sub_nonneg.mpr ((sum_nonpos h).trans (hw p))

theorem same {i : I} (hi : i ∈ s.J) {S : Finset I} (hS : S ⊆ (s.plans i).set) :
    mass ends s.residual S = mass ends (fun p => w p-(s.plans i).pay p) S := by
  unfold mass
  apply sum_congr rfl
  intro p _
  split
  · next h => exact s.within hi (h.trans hS)
  · rfl

def gap (U : Finset I) := mass ends s.residual U - ∑ i ∈ U, c i

theorem enlarge (hw : ∀ p, 0 ≤ w p) {U : Finset I} {i : I} (hi : i ∈ s.J) (hu : i ∈ U) :
    s.gap U ≤ s.gap (U ∪ (s.plans i).set) := by
  let T := (s.plans i).set
  have hh := (s.plans i).fit (U ∩ T) inter_subset_right
  have ht := (s.plans i).tight
  rw [← s.same hi inter_subset_right,away_sum' c (mem_inter.mpr ⟨hu,(s.plans i).mem⟩)] at hh
  rw [← s.same hi le_rfl,away_sum' c (s.plans i).mem] at ht
  unfold gap
  linarith only [hh,ht,mass_super ends s.residual (s.nonneg hw) U T,
    sum_union_inter (s₁ := U) (s₂ := T) (f := c)]

/-- Every paying member of U adds at most K-1 other vertices. -/
def extend (U : Finset I) :=
  U.biUnion fun i => if i ∈ s.J then (s.plans i).set else {i}

theorem inside (U : Finset I) : U ⊆ s.extend U := by
  intro i hi
  apply mem_biUnion.mpr
  refine ⟨i,hi,?_⟩
  split
  · exact (s.plans i).mem
  · simp

theorem extend_size (hk : 1 ≤ K) (U : Finset I) : (s.extend U).card ≤ K*U.card := by
  unfold extend
  refine card_biUnion_le.trans ?_
  rw [mul_comm]
  have hb (i : I) : (if i ∈ s.J then (s.plans i).set else {i}).card ≤ K := by
    split
    · exact (s.plans i).size
    · simpa
  exact (sum_le_sum fun i (_ : i ∈ U) => hb i).trans (by simp)

theorem grow (hw : ∀ p, 0 ≤ w p) (U : Finset I) : s.gap U ≤ s.gap (s.extend U) := by
  suffices aux : ∀ T : Finset I, T ⊆ U → s.gap U ≤ s.gap (U ∪ s.extend T) by
    simpa [union_eq_right.mpr (s.inside U)] using aux U le_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => simp [extend]
  | @insert i T _ ih =>
    intro h
    obtain ⟨hi,hT⟩ := insert_subset_iff.mp h
    have hh : s.extend (insert i T) =
        s.extend T ∪ (if i ∈ s.J then (s.plans i).set else {i}) := by
      unfold extend
      rw [biUnion_insert,union_comm]
    rw [hh,← union_assoc]
    refine (ih hT).trans ?_
    split
    · next h => exact s.enlarge hw h (mem_union_left _ hi)
    · rw [union_eq_left.mpr (singleton_subset_iff.mpr (mem_union_left _ hi))]

end Round
end
end Transfer

