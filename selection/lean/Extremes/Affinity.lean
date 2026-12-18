module
public import Extremes.Poisson

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


def minimum (u : Bool → ℝ) := min (u true) (u false)
def geometric (u : Bool → ℝ) := √(u true * u false)
def spread (p : Dist Bool) := 2 * geometric p

variable {u v : Bool → ℝ} {L : Rate Bool}

theorem minimum_ct : Continuous minimum :=
  (continuous_apply _).min (continuous_apply _)

theorem minimum_nn (h : 0 ≤ u) : 0 ≤ minimum u := le_min (h _) (h _)

theorem minimum_product (hu : 0 ≤ u) (hv : 0 ≤ v) :
    minimum u * minimum v ≤ minimum (u*v) :=
  le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) (minimum_nn hv) (hu _))
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) (minimum_nn hv) (hu _))

theorem geometric_ct : Continuous geometric :=
  (show Continuous (fun x : Bool → ℝ => x true * x false) from
    (continuous_apply true).mul (continuous_apply false)).sqrt

theorem geometric_product (hu : 0 ≤ u) (v : Bool → ℝ) :
    geometric u * geometric v = geometric (u*v) := by
  unfold geometric
  rw [← Real.sqrt_mul (mul_nonneg (hu _) (hu _)),Pi.mul_apply,Pi.mul_apply,mul_mul_mul_comm]

theorem spread_ct : Continuous spread := continuous_const.mul (geometric_ct.comp continuous_subtype_val)

theorem minimum_mag (p : Dist Bool) : 1 - |mag p| = 2 * minimum p := by
  unfold mag minimum
  rw [abs_eq_max_neg,max_def,min_def]
  split <;> split <;> linarith [split_mass p]

theorem weighted_min (hu : 0 ≤ u) :
    weighted prior (fun p => 1-|mag p|) u = 2 * minimum u := by
  rw [weighted_eq _ _ hu,minimum_mag,mul_left_comm]
  unfold minimum
  rw [mul_min_of_nonneg _ _ (total_nn hu),post_mul _ hu,post_mul _ hu]

theorem weighted_affinity (hu : 0 ≤ u) :
    weighted prior (fun p => -spread p) u = -2 * geometric u := by
  rw [weighted_eq _ _ hu,spread,neg_mul,mul_neg,mul_left_comm]
  unfold geometric
  rw [← sqrt_mul_self (total_nn hu),← Real.sqrt_mul (mul_nonneg (total_nn hu) (total_nn hu)),
    mul_mul_mul_comm,post_mul _ hu,post_mul _ hu]

theorem spread_eq (p : Dist Bool) : spread p = √(1-mag p ^ 2) := by
  have he : 1-mag p ^ 2 = 2 * 2 * (p true * p false) := by
    unfold mag
    nlinarith [congrArg (· ^ 2) (split_mass p)]
  rw [he,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2*2),sqrt_mul_self (by norm_num)]
  rfl

theorem output_strength (l : Valid L b) (hd : drift L = 1) :
    av (update prior L) (fun p => |mag p|) ≤ 1 - exp (L minimum - mass L) := by
  have c : Continuous (fun p => 1-|mag p|) := continuous_const.sub mag_ct.abs
  have e := updated_floor l minimum_ct (fun _ => minimum_nn) c (by
    intro u v hu hv
    rw [weighted_min hu, weighted_min (mul_nonneg hu hv),mul_assoc]
    exact mul_le_mul_of_nonneg_left (minimum_product hu hv) (by norm_num)) hd
  rw [mag_prior,abs_zero,sub_zero,one_mul,av_sub _ continuous_const mag_ct.abs,
    (av_mean _).const] at e
  linarith

theorem output_spread (l : Valid L b) (hd : drift L = 1) :
    av (update prior L) spread ≤ exp (L geometric - mass L) := by
  have c : Continuous (fun p => -spread p) := spread_ct.neg
  have e := updated_floor l geometric_ct (fun _ _ => sqrt_nonneg _) c (by
    intro u v hu hv
    rw [weighted_affinity hu,weighted_affinity (mul_nonneg hu hv),mul_assoc,
      geometric_product hu]) hd
  rw [spread_eq,mag_prior] at e
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,sqrt_one,
    neg_one_mul] at e
  simpa only [av,integral_neg,neg_le_neg_iff] using e

end
end Selection.Extremes
