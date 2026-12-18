module
public import Bethe.GWExtinction

@[expose] public section
namespace Bethe.GW.Data
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} (D : Data W)

def second : ℝ≥0∞ := ∫⁻ s, (s.1:ℝ≥0∞)^2 ∂D.sites

def factorial : ℝ≥0∞ := ∫⁻ s, (s.1:ℝ≥0∞)*↑(s.1-1) ∂D.sites

theorem finite_first :
    (∫⁻ s, (s.1:ℝ≥0∞) ∂D.sites) = ENNReal.ofReal D.mean := by
  rw [mean,ofReal_integral_eq_lintegral_ofReal D.finite
    (Eventually.of_forall fun s => Nat.cast_nonneg _)]
  simp

theorem factorial_eq : D.second = ENNReal.ofReal D.mean + D.factorial := by
  rw [second,factorial,← D.finite_first,← lintegral_add_left
    (meas_discrete (fun i : ℕ => (i:ℝ≥0∞)) measurable_fst)]
  apply lintegral_congr
  rintro ⟨n,_⟩
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one,Nat.cast_succ];ring

theorem infinite (h : D.second = ∞) : D.factorial = ∞ := by
  by_contra ht
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ht⟩ (D.factorial_eq.symm.trans h)

variable [D.Positive]

theorem descendants_mean :
    (∫⁻ t, (Branch.count t : ℝ≥0∞) ∂D.palm) = D.factorial / ENNReal.ofReal D.mean := by
  let f (t : Tip W) : ℝ≥0∞ := Branch.count t
  have hm : Measurable f := meas_discrete (fun i : ℕ => (i:ℝ≥0∞)) Branch.count_m
  have he (s : Site W) :
      ∑ i ∈ range s.1, f (point i s) = (s.1:ℝ≥0∞)*↑(s.1-1) := by
    refine (sum_congr rfl fun i hi => show f (point i s) = (↑(s.1-1):ℝ≥0∞) from ?_).trans ?_
    · rw [show f (point i s) = ↑((root (point i s)).1-1) from rfl,root_point (mem_range.mp hi)]
    rw [sum_const,card_range,nsmul_eq_mul]
  have hs : D.factorial = ENNReal.ofReal D.mean * ∫⁻ t, f t ∂D.palm :=
    (lintegral_congr fun s => (he s).symm).trans (D.size_bias f hm)
  rw [hs,div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr D.positive).ne' ENNReal.ofReal_ne_top,one_mul]

theorem reproduction {p : ℝ} (hp : 0 ≤ p) :
    Growth.mean D.palm Branch.count p = ENNReal.ofReal p * (D.factorial / ENNReal.ofReal D.mean) := by
  rw [Growth.mean,← D.descendants_mean,← lintegral_const_mul _
    (meas_discrete (fun i : ℕ => (i:ℝ≥0∞)) Branch.count_m)]
  exact lintegral_congr fun t => by rw [ENNReal.ofReal_mul hp,ENNReal.ofReal_natCast]

end
end Bethe.GW.Data
