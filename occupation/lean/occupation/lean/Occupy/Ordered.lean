module
public import Occupy.Average

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

variable {I : Type} {S : Finset I} {w : I → ℝ} {a : I} {n : ℕ}

def ord (n : ℕ) (S : Finset I) (w : I → ℝ) :=
  (n.factorial:ℝ) * ∑ T ∈ S.powersetCard n, ∏ i ∈ T, w i

@[simp] theorem ord_zero (S : Finset I) (w : I → ℝ) : ord 0 S w = 1 := by
  simp [ord]

theorem ord_last (h : S.card < n) (w : I → ℝ) : ord n S w = 0 := by
  simp [ord,powersetCard_eq_empty.mpr h]

theorem ord_expand (S : Finset I) (w : I → ℝ) :
    ∏ i ∈ S, (1+w i) = ∑ n ∈ range (S.card+1), ord n S w / n.factorial := by
  rw [prod_one_add,sum_powerset]
  apply sum_congr rfl
  intro n _
  have := Nat.factorial_pos n
  exact (mul_div_cancel_left₀ _ (show (n.factorial:ℝ) ≠ 0 by positivity)).symm

variable [DecidableEq I]

theorem elem_mark (ha : a ∈ S) (n : ℕ) (w : I → ℝ) :
    w a * (∑ T ∈ (S.erase a).powersetCard n, ∏ i ∈ T, w i) =
      ∑ T ∈ S.powersetCard (n+1) with a ∈ T, ∏ i ∈ T, w i := by
  rw [mul_sum]
  have h (T) (ht : T ∈ (S.erase a).powersetCard n) : a ∉ T :=
    fun hu => notMem_erase _ _ ((mem_powersetCard.mp ht).1 hu)
  refine sum_bij' (fun T _ => insert a T) (fun T _ => T.erase a) ?_ ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset ha (hs.trans (erase_subset _ _)),by rw [card_insert_of_notMem (h T ht),hc]⟩,
      mem_insert_self _ _⟩
  · intro T ht
    obtain ⟨ht,hg⟩ := mem_filter.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨erase_subset_erase a hs, by rw [card_erase_of_mem hg,hc]; omega⟩
  · intro T ht
    exact erase_insert (h T ht)
  · intro T ht
    exact insert_erase (mem_filter.mp ht).2
  · intro T ht
    exact (prod_insert (h T ht)).symm

theorem ord_rec (n : ℕ) (S : Finset I) (w : I → ℝ) :
    ord (n+1) S w = ∑ i ∈ S, w i * ord n (S.erase i) w := by
  have he (i) (hi : i ∈ S) : w i * ord n (S.erase i) w =
      n.factorial * (∑ T ∈ S.powersetCard (n+1), if i ∈ T then ∏ j ∈ T, w j else 0) := by
    rw [ord,mul_left_comm,elem_mark hi,sum_filter]
  rw [sum_congr rfl he,← mul_sum,sum_comm,ord,Nat.factorial_succ,Nat.cast_mul,mul_comm
    (↑(n+1:ℕ):ℝ),mul_assoc,mul_sum]
  apply congrArg (fun x : ℝ => n.factorial*x)
  apply sum_congr rfl
  intro T ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  rw [sum_ite_mem,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,hc]
end
end Occupy
