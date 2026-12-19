module
public import Occupy.Cut
public import Occupy.Variance

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

def barrier (r s x : ℝ) := r*(log r-log (r-x)) + s*(log s-log (s-x))

def potential (r s : ℕ) (c u : ℝ) :=
  c * barrier r s (cut r s u) - log (mass r s c u)

def slopeGap (r s : ℕ) (c u : ℝ) := 2*c*(mean r s c u - cut r s u)

theorem barrier_diff {r s u : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : 0 ≤ u) :
    HasDerivAt (fun t => barrier r s (cut r s t)) (-2 * cut r s u) u := by
  have h := cut_diff hr hs u
  have l := sub_pos.mpr (cut_left hr hs hu)
  have g := sub_pos.mpr (cut_right hr hs hu)
  have d := disc_pos hr hs u
  have hl := (((h.const_sub r).log l.ne').const_sub (log r)).const_mul r
  have hg := (((h.const_sub s).log g.ne').const_sub (log s)).const_mul s
  unfold barrier
  convert hl.fun_add hg using 1
  field_simp
  linear_combination -cut_rule hr hs u

variable {r s : ℕ} (hr : (0:ℝ) < r) (hs : (0:ℝ) < s)
include hr hs

theorem pot_diff (c : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (potential r s c) (slopeGap r s c u) u := by
  have a := (barrier_diff hr hs hu).const_mul c
  have b := (mass_diff r s c u).log (mass_pos r s c u).ne'
  convert a.fun_sub b using 1
  · rfl
  unfold slopeGap mean;ring

theorem gap_diff (c u : ℝ) :
    HasDerivAt (slopeGap r s c)
      (2*c*((-2*c)*variance r s c u -
        (-2*(r-cut r s u)*(s-cut r s u)/disc r s u))) u := by
  exact ((mean_diff r s c u).fun_sub (cut_diff hr hs u)).const_mul (2*c)

theorem contact {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (eq : slopeGap r s c u = 0) :
    deriv (slopeGap r s c) u =
       4*c*(r-cut r s u)*(s-cut r s u)/disc r s u * (1-c*factor r s c u) := by
  have g : mean r s c u = cut r s u := by
    unfold slopeGap at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))
  have h := variance_rule r s c u
  rw [g,← cut_weight hr hs] at h
  have w := sub_pos.mpr (wlt hc hu)
  have d := disc_pos hr hs u
  rw [(gap_diff hr hs c u).deriv]
  unfold factor
  field_simp
  linear_combination -4*c*(disc r s u)*h

end
end Occupy

