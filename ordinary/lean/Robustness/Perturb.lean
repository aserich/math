module
public import Robustness.Statement

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Deterministic interpretation in terms of ordinary entrywise score errors.
One sign choice works simultaneously against every feasible competitor. -/

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {C : Joint V D} {B : Finset V} {lo hi : ℝ} {w z p : Tuple V I → ℝ}

theorem cell_le_one (r : V) (hz : Statement.admissible z) (e : Tuple V I) :
    z e ≤ 1 := by
  have hn (p : Tuple V I) (_ : p ∈ (univ : Finset (Tuple V I))) :
      0 ≤ if p r = e r then z p else 0 := by split <;> simp [hz.1]
  simpa only [ite_true,hz.2] using single_le_sum hn (mem_univ e)

def erode (w p : Tuple V I → ℝ) (g : ℝ) (e : Tuple V I) :=
  w e + (if p e = 0 then g else -g)

omit [Fintype V] [Fintype I] [LinearOrder V] [DecidableEq I] in
theorem erode_cost (p w : Tuple V I → ℝ) {g : ℝ} (hg : 0 ≤ g) (e : Tuple V I) :
    |erode w p g e - w e| ≤ g := by
  unfold erode
  rw [add_sub_cancel_left]
  split <;> simp [abs_of_nonneg hg]

theorem erode_value (r : V) (σ : Orders V I) (w : Tuple V I → ℝ) (g : ℝ)
    (hz : Statement.admissible z) :
    let p := Statement.planted r σ
    value (erode w p g) p - value (erode w p g) z =
      value w p - value w z - g * distance z p := by
  dsimp only
  rw [← value_sub,← value_sub,distance,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  have hn := hz.1 e
  have ho := cell_le_one r hz e
  unfold erode Statement.planted
  split
  · rw [abs_of_nonpos (sub_nonpos.mpr ho)]
    norm_num
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ z e-0)]
    simp
    ring

omit [DecidableEq I] in
theorem perturb_value (w' : Tuple V I → ℝ) (hz : ∀ e, |w' e - w e| ≤ lo)
    (z p : Tuple V I → ℝ) :
    value w p - value w z - lo*distance z p ≤ value w' p - value w' z := by
  rw [← value_sub,← value_sub,distance,Finset.mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  have hl := (abs_le.mp (hz e)).1
  have hu := (abs_le.mp (hz e)).2
  rcases le_total (z e) (p e) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]

theorem perturbation_iff (r : V) (σ : Orders V I) (w : Tuple V I → ℝ) {g : ℝ} (hg : 0 ≤ g) :
    let p := Statement.planted r σ
    Secure p w g ↔
      ∀ w', (∀ e, |w' e - w e| ≤ g) →
        ∀ z, Statement.admissible z → z ≠ p → value w' z < value w' p := by
  dsimp only
  constructor
  · intro sec w' h z hz hn
    have le := sec.2 z hz hn
    rw [value_sub] at le
    exact sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr le) (perturb_value w' h _ _))
  · intro all
    have hp := relabel σ (diagonal_rows r)
    refine ⟨by rw [same_truth];exact ⟨hp.nonneg,hp.rows⟩,?_⟩
    intro z hz hn
    have gap := sub_pos.mpr (all _ (erode_cost (Statement.planted r σ) w hg) z hz hn)
    rw [erode_value r σ w g hz] at gap
    rw [value_sub]
    exact sub_pos.mp gap


end
end RowLP.Stability

