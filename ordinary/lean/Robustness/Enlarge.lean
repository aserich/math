module
public import Robustness.Temporary
public import Robustness.Greedy

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Each added set frees one full crossing payment, even with overlaps. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}
    (s : ∀ i, Charge ends w c K i)
variable {U A R J S : Finset I}

def outside (U : Finset I) (i : I) := (s i).full - mass ends (s i).plan.pay U

def due (U : Finset I) (i : I) := outside s U i / den (s i).plan.set

theorem due_nn (U : Finset I) (i : I) : 0 ≤ due s U i := by
  refine div_nonneg (sub_nonneg.mpr (sum_le_sum ?_)) (den_pos _).le
  intro p _
  split
  · exact le_rfl
  · exact (s i).plan.nn p

theorem due_zero (hs : (s i).plan.set ⊆ U) : due s U i = 0 := by
  have he : (s i).full = mass ends (s i).plan.pay U := by
    apply sum_congr rfl
    intro p _
    split
    · rfl
    · next h =>
      exact le_antisymm (not_lt.mp fun ht => h (((s i).plan.site p ht).2.trans hs))
        ((s i).plan.nn p)
  rw [due,outside,he,sub_self,zero_div]

theorem unused (hi : i ∈ A) :
    outside s A i ≤ gap ends w c (s i).plan.set - gap ends w c (A ∩ (s i).plan.set) := by
  let T := (s i).plan.set
  let v := (s i).plan.pay
  have hh := (s i).plan.fit (A ∩ T) inter_subset_right
  rw [away_sum' c (mem_inter.mpr ⟨hi,(s i).plan.mem⟩)] at hh
  have le : mass ends w (A ∩ T) - mass ends v A ≤
      mass ends (fun p => w p-v p) (A ∩ T) := by
    unfold mass
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro p _
    by_cases h : ends p ⊆ A ∩ T
    · simp [h,h.trans inter_subset_left]
    · simp only [ite_eq_right h]
      split
      · exact sub_le_self _ ((s i).plan.nn p)
      · simp
  rw [outside,(s i).full_eq]
  unfold gap
  dsimp [T,v] at le hh
  linarith only [le,hh]

theorem enlarge (pair : Pairs ends w) (hw : ∀ p, 0 ≤ w p)
    (ha : U ⊆ A) (hr : R ⊆ U) (hi : i ∈ R) (hj : J ⊆ R \ (s i).plan.set) :
    potential s U A R + den (s i).plan.set * due s U i ≤
      potential s U (A ∪ (s i).plan.set) J := by
  let T := (s i).plan.set
  have ne : ∀ j ∈ J, j ∉ T := fun j h => (mem_sdiff.mp (hj h)).2
  have sub : J ⊆ R := hj.trans sdiff_subset
  have h1 := potential_remove s ha hi sub (fun h => ne i h (s i).plan.mem)
  have h2 := unused s (ha (hr hi))
  have hs := mass_super ends (reserve s U J) (reserve_nn s pair hw (sub.trans hr)) A T
  rw [reserve_disjoint s U ne,reserve_disjoint s U (S:=A ∩ T)
    (fun j hj h => ne j hj (mem_inter.mp h).2)] at hs
  have hc := sum_union_inter (s₁:=A) (s₂:=T) (f:=c)
  rw [due,mul_div_cancel₀ _ (den_pos _).ne']
  unfold outside potential gap at *
  dsimp [T] at hs hc
  linarith only [h1,h2,hs,hc]

end
end Transfer.Short
