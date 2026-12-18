module
public import OnePool.Bhattacharyya

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

/-!
A finite dyadic decomposition of the Bhattacharyya parameter. The
constant is immaterial. The polynomial factor is important for the
spectral-radius test, which needs the exact exponential rate.
-/
theorem deficit_anti (x : Belief) {i j : ℕ} (h : i ≤ j) :
    1 - m₂ x i ≤ 1 - m₂ x j := by
  apply sub_le_sub_left
  refine av_mono x (mon_ct j) (mon_ct i) fun p => ?_
  unfold mon
  rw [pow_mul,pow_mul]
  exact pow_le_pow_of_le_one (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (mag_bound p))
    (Nat.succ_le_succ h)

theorem block (x : Belief) (N : ℕ) (hN : 0 < N) :
    (1-m₂ x N)^2 ≤ 16*N*pairCost x x := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let c := (1-m₂ x N)^2 / (16*(N:ℝ)^2)
  have he (i : ℕ) (hi : i ∈ Ico N (2*N)) :
      c ≤ coeff i * (1-m₂ x i)*(1-m₂ x i) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hc : 1 / (16*(N:ℝ)^2) ≤ coeff i := by
      have hh : (2*(i:ℝ)+2) ≤ 4*N := by exact_mod_cast (show 2*i+2 ≤ 4*N by omega)
      unfold coeff
      rw [show (16:ℝ)*N^2 = (4*(N:ℝ))*(4*N) by ring]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (by linarith : 2*(i:ℝ)+1 ≤ 4*N) hh (by positivity) (by positivity))
    have hj := deficit_anti x hl
    have hp := sub_nonneg.mpr (moment_range x N).2
    rw [mul_assoc,← sq,show c = 1/(16*(N:ℝ)^2) * (1-m₂ x N)^2 by unfold c;ring]
    exact mul_le_mul hc (pow_le_pow_left₀ hp hj 2) (sq_nonneg _) (coeff_pos i).le
  have hs := pair_series x x
  have hd := (sum_le_sum he).trans ((hs.summable.sum_le_tsum _ (fun i _ =>
    mul_nonneg (mul_nonneg (coeff_pos i).le (sub_nonneg.mpr (moment_range x i).2))
      (sub_nonneg.mpr (moment_range x i).2))).trans_eq hs.tsum_eq)
  rw [sum_const,Nat.card_Ico,show 2*N-N=N by omega,nsmul_eq_mul] at hd
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd
    (show (0:ℝ) ≤ 16*N by positivity))
  unfold c;field_simp

theorem dyadic (x : Belief) (j : ℕ) :
    ((1:ℝ)/2)^j * (1-m₂ x (4^(j+1))) ≤ 8*√(pairCost x x) := by
  have h := Real.le_sqrt_of_sq_le (block x (4^(j+1)) (by positivity))
  have hi : (16:ℝ) * ((4^(j+1):ℕ):ℝ) = (8 * (2:ℝ)^j)^2 := by
    push_cast
    rw [pow_succ,mul_pow,← pow_mul,Nat.mul_comm j, pow_mul]
    norm_num;ring
  rw [hi,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at h
  rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem half (p : Bias) (j : ℕ) (h : ((1:ℝ)/2)^(j+1) < affinity p) :
    mon (4^(j+1)) (mag p) ≤ 1/2 := by
  let u := mag p ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hv : u ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (mag_bound p)
  have ht' : (((1:ℝ)/2)^(j+1))^2 ≤ 1-u :=
    (Real.le_sqrt (by positivity) (sub_nonneg.mpr hv)).mp h.le
  rw [← pow_mul,Nat.mul_comm,pow_mul,show ((1:ℝ)/2)^2=1/4 by norm_num,
    one_div,inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at ht'
  let N := 4^(j+1)
  have hN : 2 ≤ (1+(1-u))^N :=
    le_trans (b:=1+(N:ℝ)*(1-u)) (by dsimp only [N]; push_cast;linarith)
      (one_add_mul_le_pow (by linarith) N)
  have hz : (1+(1-u))^N * u^N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) hu) (by nlinarith [sq_nonneg (1-u)])
  have hq := (mul_le_mul_of_nonneg_right hN (pow_nonneg hu N)).trans hz
  rw [mon,pow_mul]
  exact (pow_le_pow_of_le_one hu hv (Nat.le_succ N)).trans (by linarith)

theorem decomposition (p : Bias) (m : ℕ) :
    affinity p ≤ ((1:ℝ)/2)^m + ∑ j ∈ range m, ((1:ℝ)/2)^j *
      (1-mon (4^(j+1)) (mag p)) := by
  induction m with
  | zero =>
    simp only [pow_zero,sum_range_zero,add_zero]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  | succ m ih =>
    rcases le_or_gt (affinity p) (((1:ℝ)/2)^(m+1)) with he|he
    · refine he.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => ?_))
      apply mul_nonneg (by positivity)
      rw [mon,pow_mul]
      exact sub_nonneg.mpr (pow_le_one₀ (sq_nonneg _)
        ((sq_le_one_iff_abs_le_one _).mpr (mag_bound p)))
    have hh := mul_le_mul_of_nonneg_left (half p m he)
      (show 0 ≤ ((1:ℝ)/2)^m by positivity)
    rw [sum_range_succ,pow_succ]
    linarith

theorem spectral_test (x : Belief) (m : ℕ) :
    bh x ≤ ((1:ℝ)/2)^m + m * (8*√(pairCost x x)) := by
  let f (p : Bias) (j : ℕ) := ((1:ℝ)/2)^j * (1-mon (4^(j+1)) (mag p))
  have hc (j) : Continuous (fun p => f p j) := by unfold f mon; have := mag_ct; fun_prop
  have hs := continuous_finsetSum (range m) (fun j _ => hc j)
  have he := av_mono x af_ct (g:=fun p => ((1:ℝ)/2)^m + ∑ j ∈ range m, f p j)
    (continuous_const.add hs) (fun p => decomposition p m)
  rw [av_add x (g:=fun p => ∑ j ∈ range m, f p j) continuous_const hs,
    av_const,av_sum _ (f:=f) (fun j _ => hc j)] at he
  refine he.trans (add_le_add le_rfl ?_)
  have hu (j : ℕ) (_ : j ∈ range m) : av x (fun p => f p j) ≤ 8*√(pairCost x x) := by
    unfold f
    rw [av_left,av_sub _ continuous_const (mon_ct _),av_const]
    exact dyadic _ j
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hu
end Stability
end Codes.Density
