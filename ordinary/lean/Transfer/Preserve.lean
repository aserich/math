module

public import Transfer.Update

@[expose] public section

namespace Transfer.Round
open Finset
noncomputable section
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} (s : Round ends w c K)

theorem paid (U : Finset I) :
    (∑ i ∈ U, c i) - (∑ i ∈ U, s.remaining i) ≤
      mass ends w (s.extend U) - mass ends s.residual (s.extend U) := by
  have hleft : (∑ i ∈ U, c i) - (∑ i ∈ U, s.remaining i) =
      ∑ i ∈ U ∩ s.J, ∑ p, (s.plans i).pay p := by
    simp only [remaining,bill,sum_sub_distrib,sub_sub_cancel,← sum_filter,filter_mem_eq_inter]
  have hright : mass ends w (s.extend U) - mass ends s.residual (s.extend U) =
      ∑ i ∈ s.J, mass ends (s.plans i).pay (s.extend U) := by
    unfold mass
    rw [← sum_sub_distrib,sum_comm (s := s.J)]
    apply sum_congr rfl
    intro p _
    by_cases h : ends p ⊆ s.extend U <;> simp [residual,h]
  rw [hleft,hright]
  refine le_trans (b := ∑ i ∈ U ∩ s.J, mass ends (s.plans i).pay (s.extend U)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro p _
    obtain ⟨hu,hj⟩ := mem_inter.mp hi
    split
    · exact le_rfl
    · next hn =>
      apply not_lt.mp
      intro hp
      apply hn
      intro j h
      exact mem_biUnion.mpr ⟨i,hu,by simpa [hj] using ((s.plans i).site p hp).2 h⟩
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ =>
      mass_nonneg ends _ (s.plans i).nn _

/-- All local constraints survive one simultaneous round. -/
theorem preserve (hk : 1 ≤ K) (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c (K*M)) : Budget ends s.residual s.remaining M := by
  intro U hu
  have hh := s.grow hw U
  unfold gap at hh
  have ht := hb (s.extend U) ((s.extend_size hk U).trans (Nat.mul_le_mul_left _ hu))
  linarith only [hh,ht,s.paid U]

variable [Fintype I]

theorem saved (Y : I → ℝ) :
    (∑ i, Y i * c i) - (∑ i, Y i * s.remaining i) = ∑ i ∈ s.J, Y i * s.bill i := by
  simp only [remaining,mul_sub,sum_sub_distrib,sub_sub_cancel,mul_ite,mul_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter]

theorem progress {X : P → ℝ} {Y : I → ℝ}
    (bal : ∀ p i, i ∈ ends p → X p ≤ Y i) :
    (∑ p, X p * w p) - (∑ i, Y i * c i) ≤
      (∑ p, X p * s.residual p) - ∑ i, Y i * s.remaining i := by
  have hh : (∑ p, X p * w p) - (∑ p, X p * s.residual p) ≤
      (∑ i, Y i * c i) - ∑ i, Y i * s.remaining i := by
    rw [s.saved Y]
    simp only [residual,mul_sub,mul_sum,sum_sub_distrib,sub_sub_cancel]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [bill,mul_sum]
    apply sum_le_sum
    intro p _
    rcases ((s.plans i).nn p).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_right (bal p i ((s.plans i).site p h).1) h.le
  linarith only [hh]

end
end Transfer.Round

