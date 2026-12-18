module
public import Bethe.Grove

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


def remnant (c x : ℝ) := log (1+c*exp (-x))

theorem remnant_bounds {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    remnant c x ∈ Set.Icc (0:ℝ) (log (1+c)) := by
  refine ⟨log_nonneg (by simpa only [le_add_iff_nonneg_right] using mul_nonneg hc.le (exp_pos (-x)).le),log_le_log (by positivity) ?_⟩
  exact add_le_add le_rfl (mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr (by linarith)))

namespace Tree
variable (T : Bethe.Tree) {c W L t s : ℝ} {d k r n : ℕ}


theorem short_branch (g : T.V → ℝ≥0∞) (v : T.V) (i : ℕ)
    (h : T.branch (fun _ => 1) k v i < k) : T.branch g k v i = T.half g v i := by
  induction k generalizing v i with
  | zero => simp [branch] at h
  | succ k ih =>
    rw [branch,Nat.cast_succ,add_comm (k:ℝ≥0∞)] at h
    rw [branch,T.branch_eq]
    dsimp only
    congr 1
    refine sum_congr rfl fun j hj => ih _ _ ?_
    have hl := single_le_sum (f:=T.flip (T.branch (fun _ => 1) k) v)
      (fun _ _ => bot_le) hj
    exact lt_of_not_ge (fun hh => h.not_ge (add_le_add le_rfl (hh.trans hl)))

def count (k : ℕ) := T.ballMass (fun _ => 1) k
def load (k : ℕ) := T.ballMass (fun v => ENNReal.ofReal (T.b v)) k

theorem short_ball (g : T.V → ℝ≥0∞) {v : T.V} (h : T.count k v < k) :
    T.ballMass g k v = T.mass g v := by
  rw [ballMass,mass,star,star]
  congr 1
  refine sum_congr rfl fun j hj => T.short_branch _ _ _ ?_
  have hl := single_le_sum (f:=T.flip (T.branch (fun _ => 1) k) v)
    (fun _ _ => bot_le) hj
  exact (hl.trans (le_add_of_nonneg_left bot_le)).trans_lt h

theorem ball_below (g : T.V → ℝ≥0∞) (v : T.V) (k : ℕ) :
    T.ballMass g k v ≤ T.mass g v :=
  add_le_add le_rfl (sum_le_sum fun _ _ => le_iSup (fun n => T.branch g n _ _) k)

theorem short_iff (v : T.V) (k : ℕ) : T.count k v < k ↔ T.size v < k := by
  refine ⟨fun h => ?_,fun h => (T.ball_below _ v k).trans_lt h⟩
  exact (T.short_ball (fun _ => 1) h).symm.trans_lt h

def localBonus (c : ℝ) (k : ℕ) (v : T.V) :=
  if T.count k v < k then (T.count k v).toReal⁻¹ * remnant c (T.load k v).toReal else 0

theorem bonus_eq (c : ℝ) (k : ℕ) (v : T.V) :
    T.localBonus c k v = if T.size v < k then T.correction c v else 0 := by
  unfold localBonus
  by_cases h : T.count k v < k
  · rw [ite_eq_left h,ite_eq_left ((T.short_iff _ _).mp h),count,load,T.short_ball _ h,T.short_ball _ h]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt (T.short_iff _ _).mpr h)]

theorem bonus_meas (c : ℝ) (k : ℕ) : Measurable (T.localBonus c k) := by
  simp_rw [show T.localBonus c k = _ from funext (T.bonus_eq c k)]
  exact Measurable.ite (measurableSet_lt T.msize measurable_const) (T.mcorrection _) measurable_const

theorem corr_bounds (hc : 0 < c) (v : T.V) :
    T.correction c v ∈ Set.Icc (0:ℝ) (log (1+c)) := by
  have hh := remnant_bounds hc (x:=(T.fieldSum v).toReal) ENNReal.toReal_nonneg
  exact ⟨mul_nonneg (T.reciprocal_unit v).1 hh.1,
    (mul_le_of_le_one_left hh.1 (T.reciprocal_unit v).2).trans hh.2⟩

theorem corr_int (hc : 0 < c) : Integrable (T.correction c) T.μ :=
  (integrable_const (log (1+c))).mono' (T.mcorrection c).aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (T.corr_bounds hc v).1]; exact (T.corr_bounds hc v).2)

theorem bonus_bounds (hc : 0 < c) (k : ℕ) (v : T.V) :
    T.localBonus c k v ∈ Set.Icc (0:ℝ) (T.correction c v) := by
  rw [T.bonus_eq]
  have hh := (T.corr_bounds hc v).1
  split
  · exact ⟨hh,le_rfl⟩
  exact ⟨le_rfl,hh⟩

theorem bonus_error (hc : 0 < c) (hk : 0 < k) (v : T.V) :
    T.correction c v ≤ T.localBonus c k v + log (1+c)/k := by
  have hl := log_nonneg (show 1 ≤ 1+c by linarith)
  rw [T.bonus_eq];split
  · exact le_add_of_nonneg_right (by positivity)
  next he =>
    rw [zero_add,div_eq_inv_mul]
    refine mul_le_mul ?_ (remnant_bounds hc ENNReal.toReal_nonneg).2
      (remnant_bounds hc ENNReal.toReal_nonneg).1 (by positivity)
    unfold reciprocal
    by_cases h : T.size v = ∞
    · rw [h,ENNReal.toReal_top,inv_zero];positivity
    exact inv_anti₀ (by positivity) (by
      simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono h (not_lt.mp he))
end Tree
end
end Bethe
