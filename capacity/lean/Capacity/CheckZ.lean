module

public import Capacity.Check

/-! Bhattacharyya bounds for a parity check on any finite number of sockets. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

theorem sqrt_product {I : Type} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    √(1 - ∏ i ∈ s, f i) ≤ ∑ i ∈ s, √(1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [prod_insert h,sum_insert h]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
    have hu := prod_le_one₀ (s:=s) (fun i _ ↦ (hf i).1) (fun i _ ↦ (hf i).2)
    rw [add_sq,Real.sq_sqrt (sub_nonneg.mpr (hf a).2),
      Real.sq_sqrt (sub_nonneg.mpr hu)]
    have hc := mul_nonneg (Real.sqrt_nonneg (1-f a)) (Real.sqrt_nonneg (1-∏ i ∈ s, f i))
    linarith only [hc,mul_nonneg (sub_nonneg.mpr (hf a).2) (sub_nonneg.mpr hu)]

theorem sqrt_single {I : Type} [Fintype I] (f : I → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (i : I) : √(1-f i) ≤ √(1-∏ j,f j) := by
  classical
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ _)
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (hf i).1 (prod_le_one₀ (fun j _ ↦ (hf j).1) fun j _ ↦ (hf j).2)

namespace Ch

variable {I : Type} [Fintype I] [DecidableEq I] (x : I → BC)

theorem Z_check :
    (check x).Z = (feeds x).E (fun y ↦ √(1 - ∏ i, ((x i).bias (y i):ℝ)^2)) := by
  rw [Z_post]
  exact check_even x fun r ↦ √(1-r)

theorem Z_check_high : (check x).Z ≤ ∑ i,(x i).Z := by
  rw [Z_check]
  refine le_trans ((feeds x).mono (fun y ↦ sqrt_product univ
    (fun i ↦ ((x i).bias (y i):ℝ)^2) (fun i ↦ ⟨sq_nonneg _,sq_bound _⟩))) ?_
  rw [FD.sum]
  apply le_of_eq
  exact Fintype.sum_congr _ _ fun i ↦ (FD.pi_E_coord
    (fun i ↦ (x i).observed) i (fun z ↦ √(1 - ((x i).bias z:ℝ)^2))).trans
      ((x i).Z_post).symm

theorem Z_check_low (i : I) : (x i).Z ≤ (check x).Z := by
  rw [Z_check,Z_post]
  refine le_trans ?_ ((feeds x).mono (fun y ↦ sqrt_single
    (fun j ↦ ((x j).bias (y j):ℝ)^2) (fun j ↦ ⟨sq_nonneg _,sq_bound _⟩) i))
  exact le_of_eq ((FD.pi_E_coord (fun i ↦ (x i).observed) i
    (fun z ↦ √(1 - ((x i).bias z:ℝ)^2))).symm)

end Ch
end
end Capacity

