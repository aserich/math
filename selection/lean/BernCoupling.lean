import CountSeries
open Selection Real Finset ProbabilityTheory MeasureTheory
noncomputable section
namespace Sparse.Edges
open Sparse.Counts

/-- Only zeros of the Poisson variable need randomization. -/
def coupling (u : ℝ) (m : ℕ) (b : Bool) :=
  if b then pm u m - (if m = 0 then 1-u else 0) else (if m = 0 then 1-u else 0)

theorem coupling_laws {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    (∀ m b, 0 ≤ coupling u m b) ∧
    (∀ m, ∑ b, coupling u m b = pm u m) ∧
    ∀ b : Bool, HasSum (fun m => coupling u m b) (if b then u else 1-u) := by
  have h0 : HasSum (fun m : ℕ => if m = 0 then 1-u else 0) (1-u) := by
    simpa using (hasSum_ite_eq (0:ℕ) (1-u))
  have hs : HasSum (pm u) 1 := by
    exact (hasSum_one_poissonMeasure u.toNNReal).congr_fun fun m => poissonMeasure_real_singleton _ _
  refine ⟨?_,fun m => by simp [coupling],?_⟩
  · intro m b
    cases b
    · simp [coupling]; split <;> linarith [h.2]
    · by_cases hm : m = 0
      · simpa [coupling,hm,pm_eq h.1] using sub_nonneg.mpr (one_sub_le_exp_neg u)
      · simpa [coupling,hm] using (show 0 ≤ pm u m from measureReal_nonneg)
  · intro b
    cases b
    · exact h0
    · simpa [coupling] using hs.sub h0

theorem coupling_distance {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun m : ℕ => ∑ b : Bool, coupling u m b * |(m:ℝ) - (if b then 1 else 0)|)
      (2*(u-1+exp (-u))) := by
  have hm : HasSum (fun m : ℕ => (m:ℝ) * pm u m) u := by
    have hh := (poisson_first u).mul_left (exp (-u))
    rw [← mul_assoc,mul_comm (exp _),mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at hh
    exact hh.congr_fun fun m => by rw [pm_eq h.1];ring
  have ht := (coupling_laws h).2.2 true
  have he := (hm.sub ht).add (hasSum_ite_eq (0:ℕ) (2*(u-1+exp (-u))))
  simp only [ite_true,sub_self,zero_add] at he
  refine he.congr_fun fun m => ?_
  cases m with
  | zero =>
    simp [coupling,pm_eq h.1]
    ring
  | succ m =>
    simp [coupling]
    ring
end Sparse.Edges
