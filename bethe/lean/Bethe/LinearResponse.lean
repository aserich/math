module
public import Bethe.Magnetization

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ)

def slopeAt (v : T.V) (i : ℕ) := dg c (T.w v i) (T.flip u v i)

def incrementAt (v : T.V) (i : ℕ) (h : ℝ) :=
  g c (T.w v i) (T.flip u v i+h) - g c (T.w v i) (T.flip u v i)

/-- Raise the uniform field by h for a finite depth, holding the
exterior messages fixed. On a branch the incoming port is excluded. -/
def raiseHalf (h : ℝ) : ℕ → T.V → ℕ → ℝ
  | 0, _, _ => 0
  | r+1, v, i => h + ∑ j ∈ (T.ports v).erase i,
      T.incrementAt c u v j (T.flip (raiseHalf h r) v j)

def raiseFull (r : ℕ) (v : T.V) (h : ℝ) :=
  h + ∑ j ∈ T.ports v, T.incrementAt c u v j (T.flip (T.raiseHalf c u h r) v j)

def susceptibilityHalf : ℕ → T.V → ℕ → ℝ
  | 0, _, _ => 0
  | r+1, v, i => 1 + ∑ j ∈ (T.ports v).erase i,
      T.slopeAt c u v j * T.flip (susceptibilityHalf r) v j

def susceptibilityFull (r : ℕ) (v : T.V) :=
  1 + ∑ j ∈ T.ports v, T.slopeAt c u v j * T.flip (T.susceptibilityHalf c u r) v j

def trialResponse (b : T.V → ℝ) (r : ℕ) (v : T.V) (h : ℝ) :=
  spin c (T.total c b u v + T.raiseFull c u r v h)

variable {T c u} {r : ℕ} {h : ℝ}

@[simp] theorem incrementAt_zero (v : T.V) (i : ℕ) : T.incrementAt c u v i 0 = 0 := by simp [incrementAt]

@[simp] theorem half_zero (r : ℕ) (v : T.V) (i : ℕ) : T.raiseHalf c u 0 r v i = 0 := by
  induction r generalizing v i with
  | zero => rfl
  | succ r ih => simp [raiseHalf,flip,ih]

@[simp] theorem full_zero (r : ℕ) (v : T.V) : T.raiseFull c u r v 0 = 0 := by
  simp [raiseFull,flip]

@[simp] theorem trial_zero (b : T.V → ℝ) (r : ℕ) (v : T.V) :
    T.trialResponse c u b r v 0 = spin c (T.total c b u v) := by simp [trialResponse]

theorem incrementAt_nn (hc : 0 < c) (v : T.V) (i : ℕ) (hh : 0 ≤ h) :
    0 ≤ T.incrementAt c u v i h :=
  sub_nonneg.mpr (g_mono hc (T.hw v i) (le_add_of_nonneg_right hh))

theorem half_nn (hc : 0 < c) (hh : 0 ≤ h) (r : ℕ) (v : T.V) (i : ℕ) :
    0 ≤ T.raiseHalf c u h r v i := by
  induction r generalizing v i with
  | zero => exact le_rfl
  | succ r ih =>
    rw [raiseHalf]
    exact add_nonneg hh (sum_nonneg fun j _ => incrementAt_nn hc _ _ (ih _ _))

theorem full_nn (hc : 0 < c) (hh : 0 ≤ h) (r : ℕ) (v : T.V) :
    0 ≤ T.raiseFull c u r v h :=
  add_nonneg hh (sum_nonneg fun j _ => incrementAt_nn hc v j (half_nn hc hh r _ _))

theorem response_nn (hc : 0 < c) (b : T.V → ℝ) (hh : 0 ≤ h) (r : ℕ) (v : T.V) :
    spin c (T.total c b u v) ≤ T.trialResponse c u b r v h :=
  (spin_strict hc).monotone (le_add_of_nonneg_right (full_nn hc hh r v))

end
end Bethe.Tree
