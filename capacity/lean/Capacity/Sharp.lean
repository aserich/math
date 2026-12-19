module

public import Capacity.Subset

/-!
Sharpness at a fixed pair. The two integrality cases for the product
of first moments correspond to all check replies being uninformative
or perfect for that user.
-/

@[expose] public section
namespace Capacity
open Real Set
noncomputable section

private theorem strict_complement {a b : ℕ → ℝ} {u : ℝ}
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hu : HasSum (fun i ↦ coeff i * part (a i) (b i)) u)
    (ha0 : 0 < a 0) : a 0 / 2 < 1-u := by
  have hc : 1/2 < coeff 0 := by
    unfold coeff
    rw [lt_div_iff₀ log2pos]
    have h := log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    norm_num [weight]
    linarith
  have h0 := sum_le_hasSum {0} (fun i _ ↦ sub_nonneg.mpr
    (mul_le_of_le_one_right (coeff_pos i).le
      ((part_le (ha i) (hb i)).trans (sub_le_self 1 (ha i).1)))) (coeff_sum.sub hu)
  rw [Finset.sum_singleton] at h0
  linarith only [h0,mul_le_mul_of_nonneg_left (part_le (ha 0) (hb 0)) (coeff_pos 0).le,
    mul_lt_mul_of_pos_right hc ha0]

private theorem residual_pos {a b : ℕ → ℝ} {u : ℝ}
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hu : HasSum (fun i ↦ coeff i * part (a i) (b i)) u)
    (ha0 : a 0 < 1) : 0 < u := by
  have h0 := sum_le_hasSum {0} (fun i _ ↦ mul_nonneg (coeff_pos i).le
    (part_nonneg (ha i) (hb i))) hu
  rw [Finset.sum_singleton] at h0
  apply lt_of_lt_of_le _ h0
  apply mul_pos (coeff_pos _)
  apply mul_pos (sub_pos.mpr ha0)
  have ht := mul_nonneg (ha 0).1 (hb 0).1
  have h := pow_lt_one₀ ht ((mul_le_of_le_one_right (ha 0).1 (hb 0).2).trans_lt ha0)
    (show (15:ℕ) ≠ 0 by decide)
  exact sub_pos.mpr ((mul_le_of_le_one_left (pow_nonneg ht _) (hb 0).2).trans_lt h)

private theorem product_control (μ ν : Law) :
    MomentControl (fun i ↦ moment μ i * moment ν i) := by
  rw [show (fun i ↦ moment μ i * moment ν i) = moment (merge μ ν) from
    funext (fun i ↦ (moment_merge μ ν i).symm)]
  exact moment_control _

theorem strict_parity (μ ν : Law) {h : ℝ} (hh : 0 ≤ h)
    (hu : h ≤ 17/16*uAfter μ ν) (hc : 16/17*(1-uAfter μ ν) ≤ 1-h)
    (hdeg : 0 < uAfter μ ν → h < 17/16*uAfter μ ν)
    (h0 : 0 < moment μ 0 * moment ν 0) (h1 : moment μ 0 * moment ν 0 < 1) :
    h + (1-h)*vAfter μ ν < totalCorrelation μ ν := by
  have ha := moment_range μ
  have hb := moment_range ν
  have u := uAfter_series μ ν
  have v := vAfter_series μ ν
  have T := totalCorrelation_series μ ν
  have hm := product_control μ ν
  by_cases H : moment μ 0 * moment ν 0 ≤ 4/5
  · have a0 := h0.trans_le (mul_le_of_le_one_right (ha 0).1 (hb 0).2)
    have b0 := h0.trans_le (mul_le_of_le_one_left (hb 0).1 (ha 0).2)
    have hh' : 16/17 * (moment μ 0/2) < 1-h := by
      linarith only [hc,strict_complement ha hb u a0]
    have hv' := complement hb ha v
    have hp := mul_lt_mul_of_pos_right hh' (show 0 < moment ν 0 / 2 by positivity)
    have hp' := mul_le_mul_of_nonneg_left hv' (show 0 ≤ 1-h by linarith)
    have hd : 1-totalCorrelation μ ν ≤ (4/17)*(moment μ 0*moment ν 0) := by
      have hs := coeff_sum.mul_right ((4/17)*(moment μ 0*moment ν 0))
      rw [one_mul] at hs
      refine hasSum_le ?_ (coeff_sum.sub T) hs
      intro i
      have hanti : moment μ i*moment ν i ≤ moment μ 0*moment ν 0 :=
        hm.decreasing (Nat.zero_le _)
      have hi := low (ha i) (hb i) (hanti.trans H)
      have H' := mul_le_mul_of_nonneg_left
        (hi.trans (mul_le_mul_of_nonneg_left hanti (by norm_num : (0:ℝ) ≤ 4/17)))
        (coeff_pos i).le
      linarith only [H']
    linarith only [hp,hp',hd]
  · have hg := large_first ha hb hm u v T (lt_of_not_ge H)
    have hv : 0 ≤ vAfter μ ν := by
      simpa using sum_le_hasSum ∅
        (fun i _ ↦ mul_nonneg (coeff_pos i).le (part_nonneg (hb i) (ha i))) v
    by_cases hμ : moment μ 0 < 1
    · have h' := hdeg (residual_pos ha hb u hμ)
      linarith only [hg,h',hv,mul_nonneg hh hv]
    · have he := le_antisymm (ha 0).2 (le_of_not_gt hμ)
      rw [he,one_mul] at h1
      linarith only [hg,hu,residual_pos hb ha v h1,mul_nonneg hh hv]

end
end Capacity

