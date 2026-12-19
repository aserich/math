module

public import Capacity.Rigidity

/-! A single row inequality that distinguishes a blind check reply
from a perfect one even at a limiting fixed point. -/
@[expose] public section
namespace Capacity
open Real Set
noncomputable section

namespace Row
variable (x : PairList)

theorem excess_nn : 0 ≤ excess x := by
  have hh := post_range x false
  rw [excess,sub_nonneg,post,post,post_p,post_v]
  rw [post,post_p] at hh
  exact parity _ _ hh.1 (by linarith only [hh.1]) (by linarith only [hh.2])

theorem stable (q b : Bool) :
    (out x q).info fair * ((out x b).residual fair)^2 ≤ 8192*excess x := by
  let μ := (x false).spectrum
  let ν := (x true).spectrum
  have hu := post_series x false
  have hv := post_series x true
  have hc : HasSum (fun j ↦ coeff j * tc (moment μ j) (moment ν j)) (corr x) :=
    totalCorrelation_series μ ν
  have hm : MomentControl (fun i ↦ moment μ i * moment ν i) := by
    rw [show (fun i ↦ moment μ i * moment ν i) = moment (merge μ ν) from
      funext (fun i ↦ (moment_merge μ ν i).symm)]
    exact moment_control _
  have ha := moment_range μ
  have hb := moment_range ν
  by_cases ht : moment μ 0*moment ν 0 ≤ 4/5
  · have h1 := complement ha hb hu
    have h2 := complement hb ha hv
    have hp := mul_le_mul h1 h2 (by linarith only [(hb 0).1])
      (sub_nonneg.mpr (post_range x false).2)
    have hd : 1 - corr x ≤ (4/17)*(moment μ 0 * moment ν 0) := by
      have hs := coeff_sum.mul_right ((4/17)*(moment μ 0 * moment ν 0))
      rw [one_mul] at hs
      refine hasSum_le ?_ (coeff_sum.sub hc) hs
      intro i
      have hanti : moment μ i * moment ν i ≤ moment μ 0 * moment ν 0 :=
        hm.decreasing (Nat.zero_le _)
      have hi := low (ha i) (hb i) (hanti.trans ht)
      have hx := mul_le_mul_of_nonneg_left
        (hi.trans (mul_le_mul_of_nonneg_left hanti (by norm_num : (0:ℝ) ≤ 4/17)))
        (coeff_pos i).le
      linarith only [hx]
    have hg : moment μ 0 * moment ν 0 ≤ 68*excess x := by
      unfold excess
      linarith only [hd,hp]
    have he := pow_le_one₀ (Ch.residual_nonneg fair (out x b))
      ((Ch.residual_le fair _).trans_eq FD.ent_fair) (n:=2)
    exact (mul_le_of_le_one_right (Ch.info_nonneg fair _) he).trans
      ((reply_info x q).trans (hg.trans (by linarith only [excess_nn x])))
  have he := large_first ha hb hm hu hv hc (lt_of_not_ge ht)
  have hg : post x false + post x true ≤ 16*excess x := by
    unfold excess
    linarith only [he,mul_nonneg (post_range x false).1 (post_range x true).1]
  have hw := (reply_le_cost x b).trans (row_upper x)
  refine (mul_le_of_le_one_left (sq_nonneg _)
    ((Ch.info_le fair _).trans_eq FD.ent_fair)).trans ?_
  refine (pow_le_pow_left₀ (Ch.residual_nonneg fair _) hw 2).trans ?_
  linarith only [hg,post_sq x false,post_sq x true,
    sq_nonneg ((x false).residual fair-(x true).residual fair)]

end Row
end
end Capacity

