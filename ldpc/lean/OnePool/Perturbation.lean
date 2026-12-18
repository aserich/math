module
public import OnePool.Instability

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

def perfect : Belief := lawSum fair fair fun b => pureLaw (Selection.atom b)

theorem perfect_moment (i : ℕ) : m₂ perfect i = 1 := by
  rw [OnePool.moment,perfect,lawSum_av _ _ _ (mon_ct _)]
  refine (fair.eq (g:=fun _ => 1) (fun b => ?_)).trans (fair.const 1)
  rw [av_pure,mag,Selection.Dist.atom_E,mon,pow_mul]
  cases b <;> simp [bit]

def perturb (x : Belief) (t : ℝ) := chord fair perfect x t

theorem perturb_moment (x : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    1 - m₂ (perturb x t) i = t * (1-m₂ x i) := by
  rw [perturb,moment_chord _ _ _ ht,perfect_moment];ring

/-- At least two erasures out of j+1. The quadratic upper bound costs
exactly one copy of the entropy of two observations. -/
theorem double_bound (j : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    1 + j*z^(j+1) - (j+1:ℝ)*z^j ≤ j*(j+1:ℝ)/2*(1-z)^2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ hz.1 hz.2 (n:=j))
      (show 0 ≤ (j+1:ℝ)*(1-z)^2 by positivity)
    push_cast
    rw [pow_succ z (j+1)]
    rw [pow_succ] at ih
    rw [pow_succ]
    linarith only [ih,hp]

theorem check_estimate (j : ℕ) (x : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    -(j:ℝ)/2 * t^2 * pairCost x x ≤ correction (perturb x t) (j+1) / (j+1:ℝ) := by
  let z := perturb x t
  let c := -((j:ℝ)+1) * (j:ℝ)/2 * t^2
  suffices hh : c * pairCost x x ≤ correction z (j+1) by
    refine (le_div_iff₀ (by positivity : 0 < (j+1:ℝ))).mpr ?_
    exact le_trans (le_of_eq (by unfold c;ring)) hh
  have he : correction z (j+1) = j * (log 2 - checkCost (j+1) z) -
      (j+1:ℝ)*(log 2 - checkCost j z) := by
    simp [OnePool.correction,parityEntropy,checkCost]
  rw [he]
  refine hasSum_le (fun i => ?_) ((pair_series x x).mul_left c)
    (((ones.sub (cost_series (j+1) z)).mul_left (j:ℝ)).sub
      ((ones.sub (cost_series j z)).mul_left ((j:ℝ)+1)))
  have hb := double_bound j (moment_range z i)
  rw [perturb_moment x ht] at hb
  unfold c
  linarith only [mul_le_mul_of_nonneg_left hb (coeff_pos i).le]

def single (j : ℕ) (t : ℝ) := (j:ℝ)*(1-t)^(j-1)

theorem enough (j : ℕ) (x : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    t*single j t*(1-m₂ x i) ≤ 1 - m₂ (perturb x t) i ^ j := by
  let z := m₂ (perturb x t) i
  have hz : z ∈ Set.Icc (0:ℝ) 1 := moment_range _ _
  have hu : 1-t ≤ z := by
    unfold z perturb
    rw [moment_chord _ _ _ ht,perfect_moment,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg ht.1 (moment_nn x i))
  have hl (k : ℕ) : (k:ℝ)*z^(k-1)*(1-z) ≤ 1-z^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := pow_le_pow_of_le_one hz.1 hz.2 (Nat.sub_le k 1)
      have hd := mul_le_mul_of_nonneg_right hh
        (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hz.2))
      rw [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      linarith only [ih,hd]
  apply le_trans _ (hl j)
  have he : 1-z=t*(1-m₂ x i) := perturb_moment x ht i
  rw [he,mul_assoc t, mul_left_comm t]
  unfold single
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) hu _) (by positivity))
      (mul_nonneg ht.1 (sub_nonneg.mpr (moment_range x i).2))

theorem single_bound (j : ℕ) (x y : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t*single j t*pairCost x y ≤ residual j (perturb x t) y := by
  refine hasSum_le (fun i => ?_) ((pair_series x y).mul_left (t*single j t))
    (residual_series j (perturb x t) y)
  have h := mul_le_mul_of_nonneg_left (enough j x ht i)
    (mul_nonneg (coeff_pos i).le (sub_nonneg.mpr (moment_range y i).2))
  linarith only [h]
end Stability
end Codes.Density
