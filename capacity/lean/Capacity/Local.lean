module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
Pointwise algebra for a binary parity with sixteen inputs of each of two types.
The parameters a,b are the moments at a single index. No channel assumptions.
-/

@[expose] public section
namespace Capacity
open Real Set
noncomputable section

def part (a b : ℝ) : ℝ := (1-a) * (1-b*(a*b)^15)
def tc (a b : ℝ) : ℝ := 1 - (a*b)^16 - 16*(a+b-2*a*b)*(a*b)^15
def gap (a b : ℝ) : ℝ := tc a b - 17/16 * (part a b + part b a)
def upper (t : ℝ) : ℝ := t^15 * (16-15*t)

theorem part_nonneg {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    0 ≤ part a b := by
  apply mul_nonneg (sub_nonneg.mpr ha.2)
  apply sub_nonneg.mpr
  have ht := (mul_le_of_le_one_left hb.1 ha.2).trans hb.2
  exact (mul_le_of_le_one_right hb.1 (pow_le_one₀ (mul_nonneg ha.1 hb.1) ht)).trans hb.2

theorem part_le {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    part a b ≤ 1 - a := by
  have ha0 := ha.1
  have hb0 := hb.1
  unfold part
  exact mul_le_of_le_one_right (sub_nonneg.mpr ha.2) (sub_le_self _ (by positivity))

theorem defect_le {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    1 - tc a b ≤ upper (a*b) := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
    (pow_nonneg (mul_nonneg ha.1 hb.1) 15)
  unfold tc upper
  linarith only [h]

theorem low {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : a*b ≤ 4/5) : 1 - tc a b ≤ (4/17)*(a*b) := by
  refine (defect_le ha hb).trans ?_
  set t := a*b
  have ht0 : 0 ≤ t := mul_nonneg ha.1 hb.1
  have H : t^14 * (16-15*t) ≤ 4/17 := by
    by_cases h : t ≤ 18/25
    · have h1 := pow_le_pow_left₀ ht0 h 14
      nlinarith only [h1, mul_nonneg (pow_nonneg ht0 14) ht0]
    · have h1 := pow_le_pow_left₀ ht0 ht 14
      nlinarith only [h1, mul_nonneg (pow_nonneg ht0 14) (sub_nonneg.mpr (le_of_not_ge h))]
  unfold upper
  linarith only [mul_le_mul_of_nonneg_right H ht0]

private theorem upper_deriv (t : ℝ) :
    HasDerivAt upper (240*t^14*(1-t)) t := by
  have h := (hasDerivAt_pow 15 t).mul
    (((hasDerivAt_id' t).const_mul 15).const_sub 16)
  convert h using 1
  · rfl
  · norm_num
    ring

private theorem upper_deriv2 (t : ℝ) :
    HasDerivAt (deriv upper) (240*t^13*(14-15*t)) t := by
  rw [show deriv upper = fun x ↦ 240*x^14*(1-x) from funext (fun x ↦ (upper_deriv x).deriv)]
  have h := ((hasDerivAt_pow 14 t).const_mul 240).mul ((hasDerivAt_id' t).const_sub 1)
  convert h using 1
  norm_num
  ring

private theorem upper_convex : ConvexOn ℝ (Icc (1/2:ℝ) (9/10)) upper := by
  apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
  · exact fun x _ ↦ (upper_deriv x).differentiableAt.differentiableWithinAt
  · exact fun x _ ↦ (upper_deriv2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv upper) x
    rw [(upper_deriv2 x).deriv]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx1 : 0 ≤ 14-15*x := by linarith [hx.2]
    positivity

theorem middle {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (h0 : 1/2 ≤ a*b) (h1 : a*b ≤ 9/10) : 3/8 ≤ gap a b := by
  let t := a*b
  let c := (9/10-t)*5/2
  let d := (t-1/2)*5/2
  have hc : 0 ≤ c := by unfold c t; linarith
  have hd : 0 ≤ d := by unfold d t; linarith
  have hcd : c+d=1 := by unfold c d; ring
  have hx : c • (1/2:ℝ) + d • (9/10:ℝ) = t := by simp only [smul_eq_mul, c,d]; ring
  have hF := upper_convex.2 (show (1/2:ℝ) ∈ Icc (1/2:ℝ) (9/10) by norm_num)
    (show (9/10:ℝ) ∈ Icc (1/2:ℝ) (9/10) by norm_num) hc hd hcd
  rw [hx, smul_eq_mul, smul_eq_mul] at hF
  have hcauchy : c*(707/1000:ℝ)^2 + d*(9485/10000:ℝ)^2 ≤ t := by
    rw [← hx]
    simp only [smul_eq_mul]
    linarith only [hc,hd]
  let e := c*(707/1000) + d*(9485/10000)
  have he : e^2 ≤ t := by
    refine le_trans ?_ hcauchy
    have I : c*(707/1000:ℝ)^2 + d*(9485/10000:ℝ)^2 - e^2 =
        c*d*((707/1000:ℝ)-(9485/10000:ℝ))^2 := by
      unfold e
      linear_combination -(c*(707/1000:ℝ)^2 + d*(9485/10000:ℝ)^2)*hcd
    exact sub_nonneg.mp (I.symm ▸ (by positivity : 0 ≤ c*d*((707/1000:ℝ)-(9485/10000:ℝ))^2))
  have hs : 2*e ≤ a+b := by
    unfold t at he
    have := ha.1
    have := hb.1
    nlinarith [sq_nonneg (a-b)]
  unfold gap
  have hu : upper t ≤ c*((1/2:ℝ)^15*(16-15*(1/2))) + d*((9/10:ℝ)^15*(16-15*(9/10))) := hF
  have H : 1 - tc a b ≤ upper t := defect_le ha hb
  unfold e at hs
  linarith only [H, hu, hs, hc, hd, hcd, part_le ha hb, part_le hb ha]


private theorem two_failures {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    120*t^14*(1-t)^2 ≤ 1 - upper t := by
  apply sub_nonneg.mp
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  rw [show 1 - upper t - 120*t^14*(1-t)^2 =
       (1-t)^3 * (1 + 3*t + 6*t^2 + 10*t^3 + 15*t^4 + 21*t^5 + 28*t^6 +
        36*t^7 + 45*t^8 + 55*t^9 + 66*t^10 + 78*t^11 + 91*t^12 + 105*t^13)
        by unfold upper; ring]
  positivity

theorem part_high {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    part a b ≤ (1-a)*(16*(1-a*b)) := by
  have ht0 := mul_nonneg ha.1 hb.1
  have hpow : 1 + (16:ℕ) * ((a*b:ℝ) - 1) ≤ (1 + (a*b-1))^16 := by
    exact one_add_mul_le_pow (by linarith : -2 ≤ a*b-1) 16
  rw [show 1+(a*b-1)=a*b by ring] at hpow
  norm_num at hpow
  have H := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hb.1 ha.2) (pow_nonneg ht0 15)
  unfold part
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha.2)
  linarith only [H,hpow]

theorem high {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : 9/10 ≤ a*b) : 0 ≤ gap a b := by
  have ht0 := mul_nonneg ha.1 hb.1
  have ht1 := (mul_le_of_le_one_left hb.1 ha.2).trans hb.2
  have ha9 := ht.trans (mul_le_of_le_one_right ha.1 hb.2)
  have lhs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) ht 14)
    (sq_nonneg (1-a*b))
  have hs : (9/10:ℝ)*((1-a)+(1-b)) ≤ 1-a*b := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha9) (sub_nonneg.mpr hb.2), ha.2]
  have rhs := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht1)
  unfold gap
  linarith only [lhs, rhs, part_high ha hb, part_high hb ha, sq_nonneg (1-a*b),
    two_failures ⟨ht0,ht1⟩, defect_le ha hb]

theorem good {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : 1/2 ≤ a*b) : 0 ≤ gap a b := by
  rcases le_total (a*b) (9/10) with h|h
  · exact le_trans (by norm_num : (0:ℝ) ≤ 3/8) (middle ha hb ht h)
  · exact high ha hb h

theorem worst {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    -(9/8) ≤ gap a b := by
  rcases le_total (1/2) (a*b) with h|h
  · exact le_trans (by norm_num : -(9/8:ℝ) ≤ 0) (good ha hb h)
  · have H := low ha hb (show a*b ≤ 4/5 by linarith)
    unfold gap
    linarith only [H, part_le ha hb, part_le hb ha, ha.1, hb.1,
      mul_le_of_le_one_left hb.1 ha.2]

end
end Capacity
