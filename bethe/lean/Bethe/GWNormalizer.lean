module
public import Bethe.GWFactors

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Channel
variable {W c w u v x y : ℝ}

theorem siteLog_split (hc : 0 < c) (a : Site W) (z : Inputs W) :
    siteLog c a z =
      log (exp (a.2.val + ∑ j ∈ range a.1, g c (z j).1 (z j).2) + c)
        + ∑ j ∈ range a.1, log (minus c (z j).1 (spin c (z j).2)) := by
  let m j := minus c (z j).1 (spin c (z j).2)
  have hm (j : ℕ) : 0 < m j := minus_pos hc (z j).1.property.1 (spin_unit hc _)
  have he (j : ℕ) : 1 + (z j).1.val * k c (z j).2 = m j := by
    rw [k_eq hc,mul_div_assoc']
    rfl
  have ht (j : ℕ) : 1 + (z j).1.val * ℓ c (z j).2 = exp (g c (z j).1 (z j).2) * m j := by
    rw [g_shift hc (z j).1.property.1,mul_comm _ (m j)]
    exact (shift_mul hc (z j).1.property.1 (spin_unit hc _)).symm
  have hp := prod_pos (s:=range a.1) (fun i _ => hm i)
  rw [siteLog]
  simp_rw [ht,he]
  rw [prod_mul_distrib,← Real.exp_sum,← mul_assoc,← Real.exp_add,← add_mul,
    log_mul (by positivity) hp.ne',log_prod (fun j _ => (hm j).ne')]

theorem site_identity (hc : 0 < c) (a : Site W) (z : Inputs W)
    (hx : x = spin c (a.2.val + ∑ j ∈ range a.1, g c (z j).1 (z j).2)) :
    siteLog c a z = site c a.2 x +
      ∑ j ∈ range a.1, contribution c (z j).1 x (z j).2 := by
  rw [siteLog_split hc,site_spin hc,← hx,site]
  unfold contribution
  rw [sum_add_distrib,← Finset.mul_sum]
  ring

theorem site_log_bound (hc : 0 < c) (a : Site W) (z : Inputs W)
    (hz : ∀ j, 0 ≤ (z j).2) :
    |siteLog c a z| ≤ log 2 + W + |log c| + a.1*W := by
  let x := spin c (a.2.val + ∑ j ∈ range a.1, g c (z j).1 (z j).2)
  have hx : UnitProb x := spin_unit hc _
  rw [site_identity hc a z (x:=x) rfl]
  refine (abs_add_le ..).trans (add_le_add (site_abs a.2.property.1 a.2.property.2 hx c)
    ((abs_sum_le_sum_abs ..).trans ?_))
  have he j := contribution_bound hc (z j).1.property.1 hx (hz j)
  exact (sum_le_sum (s:=range a.1) fun i _ =>
    (abs_of_nonneg (he i).1).trans_le ((he i).2.trans (z i).1.property.2)).trans_eq (by simp)

end
end Bethe.GW
