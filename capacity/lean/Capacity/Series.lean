module

public import Capacity.Weights
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
Derive the Shannon expansion from the logarithm series.
The extension to the closed interval permits singular channels.
-/

@[expose] public section
namespace Capacity
open Real Set
noncomputable section

def information (z : ℝ) : ℝ := log 2 - binEntropy ((1-z)/2)

private theorem information_eq {z : ℝ} (hz : |z| < 1) :
    information z = ((log (1+z)-log (1-z))*z - (-log (1-z^2)))/2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  have hm : 0 < 1-z := by linarith
  have hp : 0 < 1+z := by linarith
  rw [information,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  dsimp only
  rw [show 1-(1-z)/2=(1+z)/2 by ring, show 1-z^2=(1+z)*(1-z) by ring,
      log_div hm.ne' (by norm_num), log_div hp.ne' (by norm_num), log_mul hp.ne' hm.ne']
  ring

private theorem series_open {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n ↦ weight n * (z^2)^(n+1)) (information z) := by
  have h2 : |z^2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hz (by decide)
  rw [information_eq hz]
  apply HasSum.congr_fun ((((hasSum_log_sub_log_of_abs_lt_one hz).mul_right z).sub
    (hasSum_pow_div_log_of_abs_lt_one h2)).div_const 2)
  intro n
  unfold weight
  rw [← pow_mul, show 2*(n+1)=2*n+1+1 by omega, pow_succ z (2*n+1)]
  field_simp
  ring

private theorem series_norm (n : ℕ) (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖weight n * (z^2)^(n+1)‖ ≤ weight n := by
  have hw := (weight_pos n).le
  have ht : 0 ≤ z^2 := sq_nonneg _
  have ht1 : z^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (pow_nonneg ht _))]
  exact mul_le_of_le_one_right hw (pow_le_one₀ ht ht1)

/-- The binary entropy series, unnormalized. -/
theorem information_series {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    HasSum (fun n ↦ weight n * (z^2)^(n+1)) (information z) := by
  let f := fun n (x : ℝ) ↦ weight n * (x^2)^(n+1)
  have hc : ContinuousOn (fun x ↦ ∑' n, f n x) (Icc (-1:ℝ) 1) :=
    continuousOn_tsum (f:=f) (fun n ↦
      (continuous_const.mul ((continuous_id.pow 2).pow (n+1))).continuousOn)
      summable_weight series_norm
  have hc' : Continuous information := continuous_const.sub
    (binEntropy_continuous.comp ((continuous_const.sub continuous_id').div_const 2))
  have ho : EqOn (fun x ↦ ∑' n, f n x) information (Ioo (-1:ℝ) 1) :=
    fun _ hx ↦ (series_open (abs_lt.mpr hx)).tsum_eq
  have he := ho.of_subset_closure hc hc'.continuousOn Ioo_subset_Icc_self (by
    rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)])
  have hs : Summable (fun n ↦ f n z) :=
    Summable.of_norm_bounded summable_weight (fun n ↦ series_norm n z hz)
  rw [← he hz]
  exact hs.hasSum

theorem weight_sum : HasSum weight (log 2) := by
  simpa [information] using information_series (z:=1) (by norm_num)

def coeff (n : ℕ) : ℝ := weight n / log 2

theorem log2pos : 0 < log 2 := log_pos (by norm_num)

theorem coeff_pos (n : ℕ) : 0 < coeff n := div_pos (weight_pos n) log2pos

theorem coeff_sum : HasSum coeff 1 := by
  unfold coeff
  simpa only [div_self log2pos.ne'] using weight_sum.div_const (log 2)

theorem coeff_zero : 1/2 ≤ coeff 0 := by
  unfold coeff
  rw [le_div_iff₀ log2pos]
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num [weight]
  linarith

def bits (z : ℝ) : ℝ := binEntropy ((1-z)/2) / log 2

theorem entropy_series {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    HasSum (fun n ↦ coeff n * (1-(z^2)^(n+1))) (bits z) := by
  have h := coeff_sum.sub ((information_series hz).div_const (log 2))
  unfold information at h
  rw [show 1 - (log 2 - binEntropy ((1-z)/2))/log 2 = bits z by
        unfold bits; field_simp [log2pos.ne']; ring] at h
  apply h.congr_fun
  intro n
  unfold coeff
  ring

end
end Capacity

