module
public import Robustness.Sparse

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Each transposition uses a rank-one sign pattern on the object indices. -/
variable {I : Type*} [Fintype I] [DecidableEq I]
  {i j k l : I} {B : Finset V} {A : Edge V → ℝ}

def diff (i j k : I) := (if i = k then (1:ℝ) else 0) - (if j = k then 1 else 0)

def swapCoeff (B : Finset V) (i j : I) (p : Item V I) :=
  if (p.1.val.1 ∈ B ∧ p.1.val.2 ∉ B) ∨ (p.1.val.2 ∈ B ∧ p.1.val.1 ∉ B)
    then -(diff i j p.2.1 * diff i j p.2.2) else 0

def pairing (u v : Item V I → ℝ) (A : Edge V → ℝ) :=
  ∑ p, u p * v p * A p.1

theorem swap_pairing (B : Finset V) (i j k l : I) (A : Edge V → ℝ) :
    pairing (swapCoeff B i j) (swapCoeff B k l) A =
      boundary A B * (diff k l i - diff k l j)^2 := by
  let d := fun x => diff i j x * diff k l x
  have hd : (∑ x, d x) = diff k l i - diff k l j := by
    unfold d
    unfold diff
    simp [sub_mul,ite_mul,sum_sub_distrib]
  unfold pairing boundary
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  by_cases e : (p.val.1 ∈ B ∧ p.val.2 ∉ B) ∨ (p.val.2 ∈ B ∧ p.val.1 ∉ B)
  · simp only [swapCoeff,ite_eq_left e]
    rw [← hd,pow_two,Finset.mul_sum,Finset.mul_sum]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    unfold d
    ring
  · simp [swapCoeff,e]

theorem swap_cost (B : Finset V) (A : Edge V → ℝ) (h : i ≠ j) :
    varianceCost (swapCoeff B i j) A = 4*boundary A B := by
  have e := swap_pairing B i j i j A
  simp only [diff,h,h.symm,ite_true,ite_false] at e
  unfold pairing at e
  unfold varianceCost
  simp_rw [pow_two]
  linarith only [e]

omit [DecidableEq I] in
theorem cost_sum (A : Edge V → ℝ) (u v : Item V I → ℝ) :
    varianceCost (u+v) A = varianceCost u A + varianceCost v A + 2*pairing u v A := by
  unfold varianceCost pairing
  rw [Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [Pi.add_apply]
  ring

theorem shared_cost (B : Finset V) (A : Edge V → ℝ)
    (h : i ≠ j) (h' : k ≠ l) (il : i ≠ l) (kj : k ≠ j)
    (one : (i = k ∧ j ≠ l) ∨ (i ≠ k ∧ j = l)) :
    varianceCost (swapCoeff B i j + swapCoeff B k l) A = 10*boundary A B := by
  rw [cost_sum,swap_cost B A h,swap_cost B A h',swap_pairing]
  rcases one with ⟨rfl,hj⟩ | ⟨hi,rfl⟩
  · simp [diff,il.symm,kj,hj.symm]
    ring
  · simp [diff,il.symm,kj,hi.symm]
    ring


omit [Fintype I] [Fintype V] in
theorem coeff_le (B : Finset V) (i j : I) (p : Item V I) :
    |swapCoeff B i j p| ≤ 1 := by
  have hd (x : I) : |diff i j x| ≤ 1 := by
    unfold diff
    split <;> split <;> norm_num
  unfold swapCoeff
  split
  · rw [abs_neg,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd _)).trans (hd _)
  · norm_num

omit [Fintype I] in
theorem coeff_zero {U : Finset I} (B : Finset V) (hi : i ∈ U) (hj : j ∈ U)
    (p : Item V I) (h : p ∉ itemsIn V U) : swapCoeff B i j p = 0 := by
  have hd (x : I) (hx : x ∉ U) : diff i j x = 0 := by
    have e : i ≠ x := fun he => hx (he ▸ hi)
    have f : j ≠ x := fun he => hx (he ▸ hj)
    simp [diff,e,f]
  by_cases e : p.2.1 ∈ U
  · have hh : p.2.2 ∉ U := fun ht => h (by simp [itemsIn,e,ht])
    simp [swapCoeff,hd _ hh]
  · simp [swapCoeff,hd _ e]

omit [Fintype I] in
theorem supported (B : Finset V) (i j : I) : Support4 (swapCoeff B i j) := by
  refine ⟨fun p => le_trans (coeff_le _ _ _ p) (by norm_num),
    {i,j},?_,coeff_zero B (by simp) (by simp)⟩
  have h := Finset.card_insert_le i ({j} : Finset I)
  rw [card_singleton] at h
  omega

omit [Fintype I] in
theorem supported_pair (B : Finset V) (i j k l : I) :
    Support4 (swapCoeff B i j + swapCoeff B k l) := by
  constructor
  · intro p
    rw [Pi.add_apply]
    apply (abs_add_le _ _).trans
    linarith only [coeff_le B i j p,coeff_le B k l p]
  · refine ⟨{i,j,k,l},?_,?_⟩
    · have h1 := Finset.card_insert_le i ({j,k,l} : Finset I)
      have h2 := Finset.card_insert_le j ({k,l} : Finset I)
      have h3 := Finset.card_insert_le k ({l} : Finset I)
      rw [card_singleton] at h3
      omega
    · intro p hp
      rw [Pi.add_apply,coeff_zero B (i:=i) (j:=j) (by simp) (by simp) p hp,
          coeff_zero B (i:=k) (j:=l) (by simp) (by simp) p hp,add_zero]

end
end RowLP.Stability

