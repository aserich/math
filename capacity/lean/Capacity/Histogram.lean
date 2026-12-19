module

public import Capacity.Block
public import Capacity.Round

/-! A one-sided exponential estimate for discrete observations. It
requires only multiplicativity of independent finite products. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section
namespace Training

variable {Y : Type} [Fintype Y] {m : ℕ}

open Classical in
def count (u : Fin m → Y) (z : Y) : ℕ := ∑ j, if u j = z then 1 else 0

omit [Fintype Y] in
theorem cast_count (u : Fin m → Y) (z : Y) : (count u z:ℝ) = ∑ j,flag (u j = z) := by
  classical
  simp [count,flag]

theorem total (u : Fin m → Y) : ∑ z,count u z = m := by
  classical
  unfold count
  rw [sum_comm]
  simp

private theorem atom (q : FD Y) (z : Y) (t : ℝ) :
    q.E (fun y ↦ exp (-t*flag (y = z))) = 1+q z * (exp (-t)-1) := by
  classical
  have he (y : Y) : exp (-t*flag (y=z)) = 1+(if y=z then exp (-t)-1 else 0) := by
    by_cases h : y=z <;> simp [h,flag]
  simp only [he,FD.add,FD.const]
  simp [FD.E,mul_ite]

private theorem laplace (q : FD Y) (z : Y) (t : ℝ) (ht : 0 ≤ t) :
    q.E (fun y ↦ exp (-t*flag (y = z))) ≤ exp (-t*q z+t^2) := by
  have he : exp (-t) ≤ 1-t+t^2 := by
    rw [exp_neg]
    refine le_trans (one_div_le_one_div_of_le (by positivity : 0 < t+1)
      (add_one_le_exp t) |>.trans' (one_div _).symm.le) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_nonneg ht 3]
  rw [atom]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left he (q.nn z),
    mul_le_mul_of_nonneg_right (q.le_one z) (sq_nonneg t)]

theorem tail (q : FD Y) (z : Y) (t : ℝ) (ht : 0 < t) (m : ℕ) :
    (FD.pi (fun _ : Fin m ↦ q)).E
      (fun u ↦ flag (count u z < (m:ℝ)*(q z - 2*t))) ≤ exp (-(m:ℝ)*t^2) := by
  let c := t*m*(q z-2*t)
  let f := fun y : Y ↦ exp (-t*flag (y = z))
  have h (u : Fin m → Y) :
      flag (count u z < (m:ℝ)*(q z - 2*t)) ≤ exp c * ∏ j,f (u j) := by
    unfold f
    rw [← Real.exp_sum,← mul_sum,← cast_count,← Real.exp_add]
    by_cases hu : count u z < (m:ℝ)*(q z - 2*t)
    · rw [flag_one hu,one_le_exp_iff]
      unfold c
      linarith only [mul_lt_mul_of_pos_left hu ht]
    rw [flag_zero hu]
    exact (exp_pos _).le
  refine ((FD.pi fun _ : Fin m ↦ q).mono h).trans ?_
  rw [FD.mul_left,FD.pi_E_prod (fun _ : Fin m ↦ q) (fun _ ↦ f),prod_const,card_univ,
    Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (q.nonneg fun _ ↦ (exp_pos _).le) (laplace q z t ht.le) m) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  unfold c
  ring

end Training
end
end Capacity

