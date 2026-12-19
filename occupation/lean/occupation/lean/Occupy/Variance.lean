module
public import Occupy.Coefficients

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

open Finset

def mean (r s : ℕ) (c u : ℝ) := first r s c u / mass r s c u
def variance (r s : ℕ) (c u : ℝ) := second r s c u / mass r s c u - mean r s c u ^2

variable (r s : ℕ) (c u : ℝ)

theorem term_diff (i : ℕ) :
    HasDerivAt (fun x => term r s c x i) (-2*c*i*term r s c u i) u := by
  have h := ((((hasDerivAt_id' u).const_mul (-2*c)).mul_const (i:ℝ)).exp).const_mul
             ((r.choose i:ℝ)*(s.choose i:ℝ))
  unfold term
  convert h using 1
  ring

theorem mass_diff : HasDerivAt (mass r s c) (-2*c*first r s c u) u := by
  let g := fun i x => term r s c x i
  have h := HasDerivAt.fun_sum (u:=range (r+1)) (A:=g) (fun i _ => term_diff r s c u i)
  convert h using 1
  · rfl
  rw [first,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem first_diff : HasDerivAt (first r s c) (-2*c*second r s c u) u := by
  have h := HasDerivAt.fun_sum (u:=range (r+1)) (A:=fun i x => (i:ℝ)*term r s c x i)
    (fun i _ => (term_diff r s c u i).const_mul (i:ℝ))
  convert h using 1
  · rfl
  rw [second,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem mean_diff : HasDerivAt (mean r s c) (-2*c*variance r s c u) u := by
  have m := mass_pos r s c u
  have h := (first_diff r s c u).fun_div (mass_diff r s c u) m.ne'
  convert h using 1
  · rfl
  unfold variance mean
  field_simp
  ring

theorem variance_rule :
    (1-weight c u) * variance r s c u =
      weight c u * (r-mean r s c u) * (s-mean r s c u) - mean r s c u ^ 2 := by
  have h := moment_rule r s c u
  have m := mass_pos r s c u
  unfold variance mean
  apply mul_left_cancel₀ m.ne'
  field_simp
  linear_combination (mass r s c u)*h

end
end Occupy

