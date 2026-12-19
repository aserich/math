module
public import Occupy.Load

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

/-- The factor by which matching without replacement changes the
    probability of prescribing distinct edges of one color. -/
def corr (n k : ℕ) := (n:ℝ)^k / n.descFactorial k

theorem corr_step (h : k < n) :
    corr n (k+1) = corr n k * (n / (n-k:ℝ)) := by
  rw [corr,corr,Nat.descFactorial_succ,pow_succ,Nat.cast_mul,Nat.cast_sub h.le]
  rw [div_mul_div_comm,mul_comm (n-k:ℝ)]

theorem corr_ge (h : k ≤ n) : 1 ≤ corr n k := by
  have hh : (0:ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.mpr h
  exact (one_le_div hh).mpr (by exact_mod_cast Nat.descFactorial_le_pow n k)

theorem corr_mono (hk : k ≤ m) (hm : m ≤ n) : corr n k ≤ corr n m := by
  induction m, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h : m < n := by omega
    have hu : (m:ℝ) < n := by exact_mod_cast h
    rw [corr_step h]
    refine (ih h.le).trans (le_mul_of_one_le_right (zero_le_one.trans (corr_ge h.le))
      ((one_le_div (sub_pos.mpr hu)).mpr ?_))
    exact sub_le_self _ (by positivity)

theorem corr_anti (hk : k ≤ m) (hm : m ≤ n) : corr n k ≤ corr m k := by
  induction k with
  | zero => simp [corr]
  | succ k ih =>
    have h : k < m := hk
    have hu : (k:ℝ) < m := by exact_mod_cast h
    have hv : (m:ℝ) ≤ n := by exact_mod_cast hm
    rw [corr_step h,corr_step (h.trans_le hm)]
    apply mul_le_mul (ih h.le) _ (div_nonneg (by positivity) (sub_nonneg.mpr (hu.le.trans hv)))
      (zero_le_one.trans (corr_ge h.le))
    rw [div_le_div_iff₀ (sub_pos.mpr (hu.trans_le hv)) (sub_pos.mpr hu)]
    nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) k)]

theorem corr_exp (h : k ≤ n) : corr n k ≤ exp k := by
  refine (corr_anti (le_refl k) h).trans ?_
  rw [corr,Nat.descFactorial_self]
  exact pow_div_factorial_le_exp _ (by positivity) _

theorem corr_limit (k : ℕ) : Tendsto (fun n => corr n k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [corr]
  | succ k ih =>
    have hg : Tendsto (fun n : ℕ => 1 - (k:ℝ)/n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(k:ℝ))).div_atTop
        tendsto_natCast_atTop_atTop |>.const_sub 1
    have he := ih.mul (hg.inv₀ one_ne_zero)
    rw [inv_one,mul_one] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [corr_step hn]
    have hn' : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hn
    rw [← div_self hn'.ne', ← sub_div,inv_div]
end
end Occupy
