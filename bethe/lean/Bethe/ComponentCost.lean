module
public import Bethe.EdgeFrame
public import Bethe.BooleanCost

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


section
variable {c x y u v i j t δ : ℝ}

/-- The correction after allowing a loss δ per vertex. -/
def clipTerm (c x i : ℝ) := max (remnant c x - i) 0

def mergeTerm (c x i y j : ℝ) :=
  clipTerm c (x+y) (i+j) - clipTerm c x i - clipTerm c y j

theorem remnant_anti (hc : 0 < c) (h : x ≤ y) : remnant c y ≤ remnant c x :=
  log_le_log (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg h)) hc.le))

theorem remnant_shift (hc : 0 < c) (h : x ≤ u) (hy : 0 ≤ y) :
    remnant c (x+y) - remnant c x ≤ remnant c (u+y) - remnant c u := by
  unfold remnant
  rw [← log_div (by positivity) (by positivity),← log_div (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),neg_add,neg_add,exp_add,exp_add]
  have hl := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h))))
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hy)))
  linarith only [hl]

theorem clip_bounds (hc : 0 < c) (hx : 0 ≤ x) (hi : 0 ≤ i) :
    clipTerm c x i ∈ Set.Icc (0:ℝ) (log (1+c)) :=
  ⟨le_max_right _ _,max_le (by linarith [(remnant_bounds hc hx).2])
    (log_nonneg (by linarith))⟩

theorem clip_anti (hc : 0 < c) (hx : x ≤ u) (hi : i ≤ t) :
    clipTerm c u t ≤ clipTerm c x i :=
  max_le_max (sub_le_sub (remnant_anti hc hx) hi) le_rfl

theorem clip_eq_zero (hc : 0 < c) (hx : 0 ≤ x) (hi : log (1+c) ≤ i) :
    clipTerm c x i = 0 := max_eq_right (sub_nonpos.mpr ((remnant_bounds hc hx).2.trans hi))

theorem clip_shift (hc : 0 < c) (hy : 0 ≤ y) (hj : 0 ≤ j) :
    clipTerm c (x+y) (i+j) - clipTerm c x i =
    max (remnant c (x+y) - remnant c x - j) (min 0 (i - remnant c x)) := by
  have hh := remnant_anti hc (show x ≤ x+y by linarith)
  unfold clipTerm
  rcases le_total i (remnant c x) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right (sub_nonpos.mpr h),← max_sub_sub_right]
    congr 1 <;> ring
  rw [max_eq_right (sub_nonpos.mpr h),min_eq_left (sub_nonneg.mpr h),
    max_eq_right (by linarith : remnant c (x+y) - (i+j) ≤ 0),
    max_eq_right (by linarith : remnant c (x+y) - remnant c x - j ≤ 0),sub_zero]

theorem merge_symm (c x i y j : ℝ) : mergeTerm c x i y j = mergeTerm c y j x i := by
  unfold mergeTerm
  rw [add_comm x,add_comm i];ring

theorem merge_nonpos (hc : 0 < c) (hy : 0 ≤ y) (hj : 0 ≤ j) : mergeTerm c x i y j ≤ 0 := by
  have hh := clip_anti hc (show x ≤ x+y by linarith) (show i ≤ i+j by linarith)
  exact sub_nonpos.mpr ((sub_nonpos.mpr hh).trans (le_max_right _ _))

theorem merge_le (hc : 0 < c) (h : x ≤ u) (hi : i ≤ t) (hy : 0 ≤ y) (hj : 0 ≤ j) :
    mergeTerm c x i y j ≤ mergeTerm c u t y j := by
  rw [mergeTerm,mergeTerm,clip_shift hc hy hj,clip_shift hc hy hj]
  exact sub_le_sub (max_le_max (sub_le_sub (remnant_shift hc h hy) le_rfl)
    (min_le_min le_rfl (sub_le_sub hi (remnant_anti hc h)))) le_rfl

theorem merge_mono {l : ℝ} (hc : 0 < c) (hu : x ≤ u) (hi : i ≤ t)
    (hv : y ≤ v) (hj : j ≤ l) (hx : 0 ≤ x) (hi' : 0 ≤ i) (hy : 0 ≤ y) (hj' : 0 ≤ j) :
    mergeTerm c x i y j ≤ mergeTerm c u t v l := by
  refine (merge_le hc hu hi hy hj').trans ?_
  rw [merge_symm,merge_symm c u t v l]
  exact merge_le hc hv hj (hx.trans hu) (hi'.trans hi)

theorem merge_abs (hc : 0 < c) (hx : 0 ≤ x) (hi : 0 ≤ i) (hy : 0 ≤ y) (hj : 0 ≤ j) :
    |mergeTerm c x i y j| ≤ 2*log (1+c) := by
  rw [abs_of_nonpos (merge_nonpos hc hy hj)]
  unfold mergeTerm
  linarith only [(clip_bounds hc hx hi).2,(clip_bounds hc hy hj).2,
    (clip_bounds hc (add_nonneg hx hy) (add_nonneg hi hj)).1]

theorem merge_free (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : log (1+c) ≤ i)
    (hj : 0 ≤ j) : mergeTerm c x i y j = -clipTerm c y j := by
  rw [mergeTerm,clip_eq_zero hc (add_nonneg hx hy) (hi.trans (le_add_of_nonneg_right hj)),
    clip_eq_zero hc hx hi,sub_self,zero_sub]

end
end
end Bethe
