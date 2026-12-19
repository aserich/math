module
public import Occupy.Signal

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}

def drift (d k L : ℕ) := activity d k 1 L (signal k)
def inverseCost (d k L : ℕ) := exp (drift d k L + activity d k 1 L (odds k))
def predictor (L : ℕ) (A : Batch r s d) (e : Wire A) :=
  exp (-drift d (r+s) L) * generating L (signal (r+s)) e

theorem predictor_pos (P : Params r s d) (L : ℕ) (A : Batch r s d) (e : Wire A) :
    0 < predictor L A e := by
  apply mul_pos (exp_pos _)
  exact prod_pos fun R h => signal_pos P.hk (in_isolated.mp h).1.1.pos

theorem predicted_square (L : ℕ) (A : Batch r s d) (e : Wire A) :
    (predictor L A e)^2 =
      exp (-(2 * drift d (r+s) L)) * generating L (doubled (r+s)) e := by
  rw [predictor,mul_pow,show -(2 * drift d (r+s) L) =
    -drift d (r+s) L + -drift d (r+s) L by ring,exp_add,← sq,generating,generating,← prod_pow]
  simp [doubled]

theorem predicted_reciprocal (L : ℕ) (A : Batch r s d) (e : Wire A) :
    (predictor L A e)⁻¹ = exp (drift d (r+s) L) * generating L (odds (r+s)) e := by
  simp [predictor,generating,odds,exp_neg,mul_comm]

theorem drift_square (d k L : ℕ) :
    -(2 * drift d k L) + activity d k 1 L (doubled k) = activity d k 1 L (sqSignal k) := by
  unfold drift activity
  rw [mul_sum,← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold doubled sqSignal
  ring

theorem drift_mixed (hk : 3 ≤ k) (d L : ℕ) :
    -drift d k L + activity d k 2 L (signal k) = activity d k 1 L (sqSignal k) := by
  unfold drift activity
  rw [← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [intensity_two hk,sqSignal]
  ring

theorem drift_inverse (hk : 3 ≤ k) (hd : 2 ≤ d) (L : ℕ) :
    inverseCost d k L ≤ (budget d k L)^2 := by
  rw [inverseCost,budget,sq,← exp_add,exp_le_exp]
  unfold drift activity
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (intensity_nn hd hk _)
  have hh := (abs_le.mp (signal_bound hk (Nat.succ_pos i))).1
  let z := signal k (i+1)
  have hz : (1:ℝ)/2 ≤ 1+z := by unfold z; linarith
  have hp : 0 < 1+z := by linarith
  change z + ((1+z)⁻¹-1) ≤ z^2 + z^2
  rw [show z + ((1+z)⁻¹-1) = z^2/(1+z) by field_simp; ring,div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg z)]

theorem predictor_square_limit (P : Params r s d) (L : ℕ) :
    Tendsto (fun A => av univ fun e => (predictor L A e)^2)
      (large r s d) (𝓝 (budget d (r+s) L)) := by
  simp_rw [predicted_square,mul_av]
  have h := (ordinary_generating P L (doubled (r+s))).const_mul
    (exp (-(2 * drift d (r+s) L)))
  rw [← exp_add,drift_square] at h
  exact h

theorem predictor_mixed_limit (P : Params r s d) (L : ℕ) :
    Tendsto (fun A => av univ fun e => Y A e * predictor L A e)
      (large r s d) (𝓝 (budget d (r+s) L)) := by
  simp_rw [predictor,mul_left_comm (Y _ _) (exp _),mul_av]
  have h := (planted_generating P L (signal (r+s))).const_mul
    (exp (-drift d (r+s) L))
  rw [← exp_add,drift_mixed P.hk] at h
  exact h

theorem predictor_inv_limit (P : Params r s d) (L : ℕ) :
    Tendsto (fun A => av univ fun e => (predictor L A e)⁻¹)
      (large r s d) (𝓝 (inverseCost d (r+s) L)) := by
  simp_rw [predicted_reciprocal,mul_av]
  rw [inverseCost,exp_add]
  exact (ordinary_generating P L (odds (r+s))).const_mul _
end
end Occupy
