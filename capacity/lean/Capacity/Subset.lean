module

public import Capacity.Parity

/-! Average all MAC subset constraints using the punctured entropies as
inclusion probabilities. The induction peels off one Bernoulli selector. -/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

theorem subset_average (I : Finset ι) (A B h : ι → ℝ)
    (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1) (G δ : ℝ)
    (constraints : ∀ S : Finset ι, S ⊆ I →
      G + (if S = ∅ then 0 else δ) ≤ ∑ i ∈ I, (if i ∈ S then B i else A i)) :
    G + δ * (1 - ∏ i ∈ I, (1-h i)) ≤ ∑ i ∈ I, ((1-h i)*A i + h i*B i) := by
  induction I using Finset.induction_on generalizing G δ with
  | empty => simpa using constraints ∅ (by simp)
  | @insert a I ha ih =>
    have h₀ : ∀ S : Finset ι, S ⊆ I →
        (G-A a) + (if S = ∅ then 0 else δ) ≤
          ∑ i ∈ I, (if i ∈ S then B i else A i) := by
      intro S hS
      have hh' := constraints S (hS.trans (subset_insert _ _))
      rw [sum_insert ha, ite_eq_right (show a ∉ S from fun e ↦ ha (hS e))] at hh'
      linarith
    have h₁ : ∀ S : Finset ι, S ⊆ I →
        (G + δ - B a) + (if S = ∅ then 0 else (0:ℝ)) ≤
          ∑ i ∈ I, (if i ∈ S then B i else A i) := by
      intro S hS
      have hh' := constraints (insert a S) (insert_subset_insert a hS)
      rw [sum_insert ha, ite_eq_right (insert_ne_empty _ _),ite_eq_left (mem_insert_self _ _)] at hh'
      have e : (∑ i ∈ I, (if i ∈ insert a S then B i else A i)) =
          ∑ i ∈ I, (if i ∈ S then B i else A i) := by
        apply sum_congr rfl
        intro i hi
        have hia : i ≠ a := by rintro rfl; contradiction
        simp only [mem_insert, hia, false_or]
      rw [e] at hh'
      simp only [ite_self,add_zero]
      linarith
    have ex := mul_le_mul_of_nonneg_left (ih _ _ h₀) (sub_nonneg.mpr (hh a).2)
    have inc := mul_le_mul_of_nonneg_left (ih _ _ h₁) (hh a).1
    rw [prod_insert ha, sum_insert ha]
    linarith only [ex,inc]

/-- At the fixed pair, n and k are counts, h is ordinary punctured entropy
and each user's μ,ν are the incoming check laws. The constraints are the
finite family of Shannon residual-entropy inequalities. -/
theorem mac_gap (I : Finset ι) (μ ν : ι → Law) (n k h : ι → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ i, h i ≤ 17/16 * uAfter (μ i) (ν i))
    (hc : ∀ i, 16/17*(1-uAfter (μ i) (ν i)) ≤ 1 - h i)
    (G δ : ℝ)
    (constraints : ∀ S : Finset ι, S ⊆ I →
      G + (if S = ∅ then 0 else δ) ≤
        ∑ i ∈ I, (if i ∈ S then n i-k i else n i*vAfter (μ i) (ν i))) :
    δ * (1 - ∏ i ∈ I, (1-h i)) ≤
      (∑ i ∈ I, (n i*totalCorrelation (μ i) (ν i) - k i*h i)) - G := by
  rw [le_sub_iff_add_le, add_comm]
  refine le_trans (subset_average I (fun i ↦ n i*vAfter (μ i) (ν i))
    (fun i ↦ n i-k i) h hh G δ constraints) ?_
  refine sum_le_sum ?_
  intro i _
  linarith only [mul_le_mul_of_nonneg_left
    (parity (μ i) (ν i) (hh i).1 (hu i) (hc i)) (hn i)]

end
end Capacity

