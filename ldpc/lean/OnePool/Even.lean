module
public import OnePool.Unrestricted
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

def divFair (x : ℝ) := (phi (1+x) + phi (1-x))/2

def coeff (n : ℕ) : ℝ := 1/((2*n+1)*(2*n+2))

def mon (n : ℕ) (x : ℝ) := x^(2*(n+1))

theorem coeff_pos (n : ℕ) : 0 < coeff n := by unfold coeff; positivity

theorem mon_nn (n : ℕ) (x : ℝ) : 0 ≤ mon n x := by
  rw [mon,pow_mul]
  positivity

theorem coeff_sum : Summable coeff := by
  apply summable_of_sum_range_le (c := 1) fun n => (coeff_pos n).le
  intro n
  let f := fun i : ℕ => 1/(2*(i:ℝ)+1)
  have he (i : ℕ) : coeff i ≤ f i - f (i+1) := by
    unfold f coeff
    push_cast
    field_simp
    linarith
  refine (sum_le_sum (s := range n) fun i _ => he i).trans ?_
  rw [sum_range_sub']
  have hh : 0 ≤ f n := by unfold f; positivity
  simpa [f] using (sub_le_self (f 0) hh)

theorem series_open {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => coeff n * mon n x) (divFair x) := by
  have ht := (Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_left x
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x^2| < 1 by rw [abs_of_nonneg (sq_nonneg _)]; exact (sq_lt_one_iff_abs_lt_one x).mpr hx)
  have hl : 0 < 1+x := by linarith [(abs_lt.mp hx).1]
  have hr : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  have he : divFair x = (x*(log (1+x) - log (1-x)) - -log (1-x^2))/2 := by
    rw [show 1-x^2 = (1+x)*(1-x) by ring,Real.log_mul hl.ne' hr.ne']
    unfold divFair phi
    ring
  rw [he]
  refine ((ht.sub hs).div_const 2).congr_fun fun n => ?_
  unfold coeff mon
  rw [← pow_mul,show 2*(n+1) = 2*n+1+1 by omega,pow_succ x (2*n+1)]
  field_simp
  ring

theorem mon_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : ‖coeff n * mon n x‖ ≤ coeff n := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (coeff_pos n),mon,← pow_abs]
  exact mul_le_of_le_one_right (coeff_pos n).le (pow_le_one₀ (abs_nonneg _) hx)

/-- The endpoint values cover noiseless observations and deterministic beliefs. -/
theorem series {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n => coeff n * mon n x) (divFair x) := by
  have hc : ContinuousOn (fun x => ∑' n, coeff n * mon n x) (Set.Icc (-1:ℝ) 1) :=
    continuousOn_tsum (f := fun n x => coeff n * mon n x)
      (fun n => (continuous_const.mul (continuous_id.pow _)).continuousOn)
      coeff_sum (fun n _ h => mon_bound (abs_le.mpr h) n)
  have hd : Continuous divFair :=
    ((phi_ct.comp (continuous_const.add continuous_id)).add
      (phi_ct.comp (continuous_const.sub continuous_id))).div_const 2
  have he : Set.EqOn (fun x => ∑' n, coeff n * mon n x) divFair (Set.Ioo (-1:ℝ) 1) :=
    fun _ h => (series_open (abs_lt.mpr h)).tsum_eq
  have hu := he.of_subset_closure hc hd.continuousOn Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)])
  rw [← hu (show x ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp hx)]
  exact (coeff_sum.of_norm_bounded (mon_bound hx)).hasSum


end
end OnePool
