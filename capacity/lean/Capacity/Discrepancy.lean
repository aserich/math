module

public import Capacity.Subset

/-!
The local bound before the BP iterates have reached a fixed point.
u,v are site socket averages. The posterior discrepancies d,e are
one-sided, allowing the update at the site to be strictly better.
-/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

theorem corrected_parity (μ ν : Law) {h u v d e : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hu : h ≤ 17/16*u) (hc : 16/17*(1-u) ≤ 1-h) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hdu : u ≤ uAfter μ ν + d) (hev : v ≤ vAfter μ ν + e) :
    h + (1-h)*v ≤ totalCorrelation μ ν + (17/16*d + e) := by
  have hu0 : 0 ≤ uAfter μ ν := by
    simpa using sum_le_hasSum ∅
      (fun i _ ↦ mul_nonneg (coeff_pos i).le
        (part_nonneg (moment_range μ i) (moment_range ν i))) (uAfter_series μ ν)
  let r := max 0 (h-17/16*d)
  have r0 : 0 ≤ r := le_max_left _ _
  have rl : h - 17/16*d ≤ r := le_max_right _ _
  have ru : r ≤ h := max_le hh.1 (by linarith)
  have r1 : r ≤ 1 := ru.trans hh.2
  have a : r ≤ 17/16 * uAfter μ ν := max_le (by linarith) (by linarith)
  have b : 16/17 * (1-uAfter μ ν) ≤ 1-r := by
    suffices r ≤ 1-16/17 * (1-uAfter μ ν) by linarith
    exact max_le (by linarith) (by linarith)
  have hv1 := mul_nonneg (sub_nonneg.mpr ru) hv
  have hv2 := mul_le_mul_of_nonneg_left hev (sub_nonneg.mpr r1)
  linarith only [rl,hv1,hv2,mul_nonneg r0 he, parity μ ν r0 a b]

variable {ι : Type*} [DecidableEq ι]

theorem local_mac (I : Finset ι) (μ ν : ι → Law) (n k h u v d e : ι → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ i, h i ≤ 17/16*u i) (hc : ∀ i, 16/17*(1-u i) ≤ 1-h i)
    (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hdu : ∀ i, u i ≤ uAfter (μ i) (ν i) + d i)
    (hev : ∀ i, v i ≤ vAfter (μ i) (ν i) + e i)
    {G δ A B cost : ℝ}
    (constraints : ∀ S : Finset ι, S ⊆ I → G + (if S = ∅ then 0 else δ) ≤
        ∑ i ∈ I, (if i ∈ S then n i-k i else n i*v i))
    (discrepancy : ∑ i ∈ I, 16*n i*(d i+e i) = A+B)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (potential : (∑ i ∈ I, (n i*totalCorrelation (μ i) (ν i) - k i*h i)) -
       G - A ≤ cost) :
    δ * (1-∏ i ∈ I, (1-h i)) - 2*(A+B) ≤ cost := by
  have h1 := subset_average I (fun i ↦ n i*v i) (fun i ↦ n i-k i) h hh G δ constraints
  have h2 : (∑ i ∈ I, ((1-h i)*(n i*v i) + h i*(n i-k i))) ≤
      (∑ i ∈ I, (n i*totalCorrelation (μ i) (ν i) - k i*h i)) +
        17/256 * ∑ i ∈ I, 16*n i*(d i+e i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi := corrected_parity (μ i) (ν i) (hh i) (hu i) (hc i) (hv i)
      (hd i) (he i) (hdu i) (hev i)
    linarith only [mul_le_mul_of_nonneg_left hi (hn i), mul_nonneg (hn i) (he i)]
  rw [discrepancy] at h2
  linarith only [h1,h2,hA,hB,potential]

theorem some_user (I : Finset ι) (h : ι → ℝ) (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    {j : ι} (hj : j ∈ I) : h j ≤ 1 - ∏ i ∈ I, (1-h i) := by
  have hprod : ∏ i ∈ I.erase j, (1 - h i) ≤ 1 := by
    exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hh i).2)
      (fun i _ ↦ sub_le_self 1 (hh i).1)
  rw [← prod_erase_mul I (fun i ↦ 1-h i) hj]
  linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (hh j).2) hprod]

end
end Capacity

