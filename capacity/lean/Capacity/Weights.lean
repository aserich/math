module

public import Capacity.Local

/-! The comparison between a band and its entire tail.
The index n in this file denotes j-1 in the paper. We work in nats. -/

@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

def weight (n : ℕ) : ℝ := 1/((2*(n:ℝ)+1)*(2*(n:ℝ)+2))

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem upper_weight {n : ℕ} (hn : 0 < n) :
    4*weight n ≤ (-1 : ℝ)/(↑(n+1):ℝ) - (-1)/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold weight
  push_cast
  field_simp
  nlinarith

theorem lower_weight (n : ℕ) :
    (-1:ℝ)/((↑(n+1):ℝ)+1/2) - (-1)/((n:ℝ)+1/2) ≤ 4*weight n := by
  unfold weight
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem tail_bound {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    4 * (∑ i ∈ Ico m n, weight i) ≤ 1/(m:ℝ) := by
  rw [Finset.mul_sum]
  let f : ℕ → ℝ := fun i ↦ (-1:ℝ)/(i:ℝ)
  have h : ∑ i ∈ Ico m n, 4*weight i ≤ ∑ i ∈ Ico m n, (f (i+1)-f i) := by
    exact sum_le_sum (fun i hi ↦ upper_weight (hm.trans_le (mem_Ico.mp hi).1))
  rw [sum_Ico_sub f hmn] at h
  have hf : f n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have H : f m = -(1/(m:ℝ)) := neg_div _ _
  linarith

theorem band_bound {m : ℕ} (hm : 3 ≤ m) :
    3/(m:ℝ) ≤ 4 * ∑ i ∈ Ico (m/6) m, weight i := by
  rw [Finset.mul_sum]
  let l := m/6
  have hl : l ≤ m := Nat.div_le_self _ _
  let f : ℕ → ℝ := fun i ↦ (-1:ℝ)/((i:ℝ)+1/2)
  have h : ∑ i ∈ Ico l m, (f (i+1)-f i) ≤ ∑ i ∈ Ico l m, 4 * weight i :=
    sum_le_sum fun i _ ↦ lower_weight i
  rw [sum_Ico_sub f hl] at h
  have hM : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  have h1 : (4:ℝ)*l + 2 ≤ m := by
    exact_mod_cast (show 4*l + 2 ≤ m by unfold l; omega)
  have h2 : (4:ℝ)/m ≤ 1/((l:ℝ)+1/2) := by
    rw [div_le_div_iff₀ hM (by positivity)]
    linarith
  have h3 := one_div_le_one_div_of_le hM (show (m:ℝ) ≤ (m:ℝ)+1/2 by linarith)
  refine le_trans ?_ h
  unfold f
  simp only [div_eq_mul_inv] at h2 h3 ⊢
  linarith only [h2,h3]

theorem summable_weight : Summable weight := by
  apply summable_of_sum_range_le (c:=1) (fun n ↦ (weight_pos n).le)
  intro n
  by_cases hn : 1 ≤ n
  · rw [← sum_range_add_sum_Ico weight hn, sum_range_one]
    have h := tail_bound (by decide : 0 < 1) hn
    rw [show weight 0 = 1/2 by norm_num [weight]]
    norm_num at h
    linarith
  · simp [show n = 0 by omega]

/-- Every partial sum through or beyond the first crossing is nonnegative. -/
theorem sum_gap {d : ℕ → ℝ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (early : ∀ i < m, 0 ≤ d i)
    (band : ∀ i ∈ Ico (m/6) m, 3/8 ≤ d i)
    (late : ∀ i, -(9/8) ≤ d i) :
    0 ≤ ∑ i ∈ range n, weight i * d i := by
  let f := fun i ↦ weight i * d i
  have h1 : (∑ i ∈ Ico (m/6) m, weight i) * (3/8) ≤ ∑ i ∈ range m, f i := by
    rw [Finset.sum_mul]
    refine le_trans (b:=∑ i ∈ Ico (m/6) m, f i) ?_ ?_
    · exact sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (band i hi) (weight_pos i).le)
    · apply sum_le_sum_of_subset_of_nonneg
      · exact fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2
      · exact fun i hi _ ↦ mul_nonneg (weight_pos i).le (early i (mem_range.mp hi))
  have h2 : (∑ i ∈ Ico m n, weight i) * (-(9/8)) ≤ ∑ i ∈ Ico m n, f i := by
    rw [Finset.sum_mul]
    exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (late i) (weight_pos i).le)
  change 0 ≤ ∑ i ∈ range n, f i
  rw [← sum_range_add_sum_Ico f hmn]
  have h3 := band_bound hm
  have h4 := tail_bound (show 0 < m by omega) hmn
  rw [div_eq_mul_inv] at h3 h4
  linarith only [h1,h2,h3,h4]

end
end Capacity

