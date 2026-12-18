module
public import Bethe.LinearResponse

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {X : ℝ → T.V → ℝ} {u p : T.V → ℕ → ℝ}


theorem increment_diff (hc : 0 < c) (v : T.V) (i : ℕ) {f : ℝ → ℝ}
    (h : HasDerivAt f L 0) (h₀ : f 0 = 0) :
    HasDerivAt (fun t => T.incrementAt c u v i (f t)) (T.slopeAt c u v i * L) 0 := by
  have he := ((g_diff hc (T.hw v i) (T.flip u v i + f 0)).comp 0
    (h.const_add (T.flip u v i))).sub_const (g c (T.w v i) (T.flip u v i))
  rw [h₀,add_zero] at he
  exact he

theorem half_diff (hc : 0 < c) (u : T.V → ℕ → ℝ) (r : ℕ) (v : T.V) (i : ℕ) :
    HasDerivAt (fun t => T.raiseHalf c u t r v i) (T.susceptibilityHalf c u r v i) 0 := by
  induction r generalizing v i with
  | zero =>
    simp only [raiseHalf,susceptibilityHalf]
    exact hasDerivAt_const _ _
  | succ r ih =>
    simp only [raiseHalf,susceptibilityHalf]
    apply (hasDerivAt_id' _).add
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    exact increment_diff hc v j (ih (T.move v j) (T.back v j)) (half_zero ..)

theorem full_diff (hc : 0 < c) (u : T.V → ℕ → ℝ) (r : ℕ) (v : T.V) :
    HasDerivAt (T.raiseFull c u r v) (T.susceptibilityFull c u r v) 0 := by
  unfold raiseFull susceptibilityFull
  apply (hasDerivAt_id' _).add
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  exact increment_diff hc v j (half_diff hc u r (T.move v j) (T.back v j)) (half_zero ..)

theorem response_diff (hc : 0 < c) (b : T.V → ℝ) (u : T.V → ℕ → ℝ) (r : ℕ) (v : T.V) :
    HasDerivAt (T.trialResponse c u b r v)
      (dspin c (T.total c b u v) * T.susceptibilityFull c u r v) 0 := by
  have he := (spin_diff hc (T.total c b u v + T.raiseFull c u r v 0)).comp 0
    ((full_diff hc u r v).const_add (T.total c b u v))
  rw [full_zero,add_zero] at he
  exact he

theorem response_limit (hc : 0 < c) (b : T.V → ℝ) (u : T.V → ℕ → ℝ) (r : ℕ) (v : T.V) :
    Tendsto (fun n => (T.trialResponse c u b r v (bias n) - spin c (T.total c b u v))/bias n)
      atTop (𝓝 (dspin c (T.total c b u v)*T.susceptibilityFull c u r v)) := by
  have he := (response_diff hc b u r v).tendsto_slope_zero_right.comp bias_right
  simpa only [Function.comp_def,zero_add,smul_eq_mul,trial_zero,div_eq_inv_mul] using he

end
end Bethe.Tree
