module
public import Robustness.Enlarge

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Pay all normalized charges at once. The capacity gap of U increases
by exactly the sum of normalized outward payments from U. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}
    (s : ∀ i, Charge ends w c K i)
variable [Fintype I]

theorem reductions (U : Finset I) :
    mass ends w U - mass ends (residual s) U = ∑ i ∈ U, mass ends (s i).paid U := by
  have he : ∑ i ∈ U, mass ends (s i).paid U = ∑ i, mass ends (s i).paid U := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    apply sum_eq_zero
    intro p _
    split
    · next hp =>
      apply le_antisymm _ ((s i).paid_nn p)
      exact not_lt.mp fun ht => hi (hp ((s i).plan.site p
        (ht.trans_le ((s i).paid_le p))).1)
    · rfl
  rw [he]
  unfold mass
  rw [← sum_sub_distrib,sum_comm (s:=univ) (t:=(univ : Finset P))]
  apply sum_congr rfl
  intro p _
  by_cases h : ends p ⊆ U <;> simp [h,residual]

theorem excess (U : Finset I) :
    gap ends (residual s) (remaining s) U = gap ends w c U + ∑ i ∈ U, due s U i := by
  have h (i : I) : due s U i = (s i).rate - mass ends (s i).paid U := by
    simp only [due,outside,Charge.rate,mass,Charge.paid,div_eq_mul_inv,
      sub_mul,Finset.sum_mul,ite_mul,zero_mul]
  have hr := reductions s U
  simp only [h,gap,remaining,sum_sub_distrib]
  linarith only [hr]

theorem preserve (hk : 2 ≤ K) (pair : Pairs ends w) (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c (2*M+K-2)) :
    Budget ends (residual s) (remaining s) M := by
  intro U hu
  let R := U.filter (fun i => ¬(s i).plan.set ⊆ U)
  have he : ∑ i ∈ R, due s U i = ∑ i ∈ U, due s U i := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi h
    exact due_zero s (by by_contra ht;exact h (mem_filter.mpr ⟨hi,ht⟩))
  have hs : R ⊆ U := filter_subset _ _
  obtain ⟨T,ht,hT⟩ := greedy (due s U) (fun i => (s i).plan.set) (potential s U)
    hk (fun i => (s i).plan.mem) (fun i => (s i).plan.size.trans (s i).cap)
    (enlarge s pair hw) (show U ⊆ U from subset_rfl) hs
    (fun i h => ⟨due_nn s U i,(mem_filter.mp h).2⟩)
  rw [potential_base,potential_end,he,← excess] at hT
  have hc := card_le_card hs
  have hm := hb T (by omega)
  exact sub_nonpos.mp (hT.trans (sub_nonpos.mpr hm))

theorem improve {X : P → ℝ} {Y : I → ℝ}
    (bal : ∀ p i, i ∈ ends p → X p ≤ Y i) :
    (∑ p, X p*w p) - (∑ i, Y i*c i) ≤
      (∑ p, X p*residual s p) - ∑ i, Y i*remaining s i := by
  have hh : (∑ p, X p*w p) - (∑ p, X p*residual s p) ≤
      (∑ i, Y i*c i) - ∑ i, Y i*remaining s i := by
    simp only [remaining,mul_sub,sum_sub_distrib,sub_sub_cancel]
    simp only [residual,mul_sub,mul_sum,sum_sub_distrib,sub_sub_cancel]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← (s i).rate_sum,mul_sum]
    apply sum_le_sum
    intro p _
    rcases ((s i).paid_nn p).eq_or_lt with h|h
    · simp [← h]
    · have he := ((s i).plan.site p (h.trans_le ((s i).paid_le p))).1
      exact mul_le_mul_of_nonneg_right (bal p i he) h.le
  linarith only [hh]

end
end Transfer.Short
