module

public import Capacity.Optimum

/-! A quantitative equality condition for regular rows. The estimate
persists under increasing finite resolutions of all observations. -/
@[expose] public section
namespace Capacity
open Real Set
noncomputable section

namespace Row
variable (x : PairList)

def post (b : Bool) := ((x b).pair (out x b)).residual fair
def corr := totalCorrelation (x false).spectrum (x true).spectrum
def excess := corr x - (post x false + (1-post x false)*post x true)

theorem post_range (b : Bool) : post x b ∈ Icc (0:ℝ) 1 :=
  ⟨Ch.residual_nonneg _ _,(Ch.residual_le fair _).trans_eq FD.ent_fair⟩

theorem post_series (b : Bool) :
    HasSum (fun j ↦ coeff j * part (moment (x b).spectrum j) (moment (x (!b)).spectrum j))
      (post x b) := by
  cases b
  · rw [post,post_p]
    exact uAfter_series _ _
  rw [post,post_v]
  exact vAfter_series _ _

theorem post_sq (b : Bool) : ((x b).residual fair)^2 ≤ post x b := by
  rw [← Ch.spectrum_H]
  let μ := (x b).spectrum
  let ν := (x (!b)).spectrum
  have he := ((law_series μ).mul_left (2*H μ)).sub (coeff_sum.mul_left (H μ ^ 2))
  rw [mul_one,show 2*H μ*H μ-H μ ^2 = H μ ^2 by ring] at he
  refine hasSum_le ?_ he (post_series x b)
  intro j
  have ha := moment_range μ j
  have hb := moment_range ν j
  have ht := mul_nonneg ha.1 hb.1
  have hu := mul_le_of_le_one_right ha.1 hb.2
  have hp := mul_le_of_le_one_left (pow_nonneg ht 15) hb.2
  have hv := hp.trans ((pow_le_of_le_one ht (hu.trans ha.2) (by decide : (15:ℕ) ≠ 0)).trans hu)
  have hc : 2*H μ*(1-moment μ j)-H μ^2 ≤ part (moment μ j) (moment ν j) := by
    unfold part
    linarith only [sq_nonneg (H μ-(1-moment μ j)),mul_le_mul_of_nonneg_left hv
      (sub_nonneg.mpr ha.2)]
  change _ ≤ coeff j*part (moment μ j) (moment ν j)
  linarith only [mul_le_mul_of_nonneg_left hc (coeff_pos j).le]

theorem replies (q : Bool) : (out x q).residual fair =
    parityH (x false).spectrum (x true).spectrum
      (if q then 16 else 15) (if q then 15 else 16) := by
  rw [out,Ch.residual_mix]
  exact (FD.agree _ (fun a ↦ rest_eq x q a)).trans (FD.const _ _)

theorem row_upper : cost x ≤ 16*((x false).residual fair+(x true).residual fair) := by
  rw [cost_eq,← Ch.spectrum_H,← Ch.spectrum_H]
  refine hasSum_le ?_ (parityH_series _ _ _ _)
    (((law_series _).add (law_series _)).mul_left 16)
  intro j
  let a := moment (x false).spectrum j
  let b := moment (x true).spectrum j
  have ha := moment_range (x false).spectrum j
  have hb := moment_range (x true).spectrum j
  have hp := one_add_mul_le_pow (show (-2:ℝ) ≤ a*b-1 by
    unfold a b
    linarith only [mul_nonneg ha.1 hb.1]) 16
  rw [show 1+(a*b-1)=a*b by ring,mul_pow] at hp
  norm_num at hp
  have he : 1-a^16*b^16 ≤ 16*((1-a)+(1-b)) := by
    unfold a b at *
    linarith only [hp,mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
  unfold a b at he
  linarith only [mul_le_mul_of_nonneg_left he (coeff_pos j).le]

theorem reply_le_cost (b : Bool) : (out x b).residual fair ≤ cost x := by
  rw [replies]
  exact sub_nonneg.mp ((Ch.gain_nonneg fair _ _).trans_eq (gain_eq x b))

theorem input_le_reply (b q : Bool) : (x b).residual fair ≤ (out x q).residual fair := by
  rw [replies,← Ch.spectrum_H]
  refine hasSum_le ?_ (law_series _) (parityH_series _ _ _ _)
  intro j
  have ha := moment_range (x false).spectrum j
  have hb := moment_range (x true).spectrum j
  apply mul_le_mul_of_nonneg_left _ (coeff_pos _).le
  apply sub_le_sub_left
  have h1 := pow_le_of_le_one ha.1 ha.2
    (by split <;> decide : (if q then 16 else 15 : ℕ) ≠ 0)
  have h2 := pow_le_of_le_one hb.1 hb.2
    (by split <;> decide : (if q then 15 else 16 : ℕ) ≠ 0)
  cases b
  · exact (mul_le_of_le_one_right (pow_nonneg ha.1 _) (h2.trans hb.2)).trans h1
  exact (mul_le_of_le_one_left (pow_nonneg hb.1 _) (h1.trans ha.2)).trans h2

theorem reply_info (q : Bool) :
    (out x q).info fair ≤ moment (x false).spectrum 0 * moment (x true).spectrum 0 := by
  let t := moment (x false).spectrum 0 * moment (x true).spectrum 0
  have h : 1-t ≤ (out x q).residual fair := by
    rw [replies]
    have he := coeff_sum.mul_right (1-t)
    rw [one_mul] at he
    refine hasSum_le ?_ he (parityH_series _ _ _ _)
    intro j
    have ha := moment_range (x false).spectrum j
    have hb := moment_range (x true).spectrum j
    apply mul_le_mul_of_nonneg_left _ (coeff_pos _).le
    apply sub_le_sub_left
    exact mul_le_mul
      ((pow_le_of_le_one ha.1 ha.2 (by split <;> decide)).trans
        ((moment_control _).decreasing (Nat.zero_le _)))
      ((pow_le_of_le_one hb.1 hb.2 (by split <;> decide)).trans
        ((moment_control _).decreasing (Nat.zero_le _)))
      (pow_nonneg hb.1 _) (moment_range _ _).1
  rw [Ch.residual,FD.ent_fair] at h
  unfold t at h
  linarith only [h]

end Row
end
end Capacity

