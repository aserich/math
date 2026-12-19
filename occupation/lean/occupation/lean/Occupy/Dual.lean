module
public import Occupy.Bound

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

def entropy (r s x : ℝ) := total x (r-x) + total x (s-x)
def time (r s x : ℝ) := (log (r-x) + log (s-x) - 2*log x) / 2

variable {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (h0 : x ≤ r*s/(r+s))
include hr hs hx h0

theorem parametrization : 0 ≤ time r s x ∧ cut r s (time r s x) = x := by
  have rs := (le_div_iff₀ (by positivity : 0 < r+s)).mp h0
  have l : 0 < r-x := sub_pos.mpr (by nlinarith)
  have h : 0 < s-x := sub_pos.mpr (by nlinarith)
  have eq : exp (2*time r s x) = (r-x)*(s-x)/x^2 := by
    rw [time,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
        exp_sub,exp_add,exp_log l,exp_log h,show (2:ℝ)*log x = log (x^2) by
          rw [log_pow]; push_cast; rfl,exp_log (by positivity)]
  constructor
  · have e : 1 ≤ exp (2*time r s x) := by
      rw [eq,le_div_iff₀ (by positivity : 0 < x^2)]
      linarith only [rs]
    linarith only [one_le_exp_iff.mp e]
  have f := disc_sq hr hs (time r s x)
  rw [eq] at f
  have g : (disc r s (time r s x)*x)^2 = (2*r*s-(r+s)*x)^2 := by
    rw [mul_pow,f]
    field_simp
    ring
  have m := mul_pos (disc_pos hr hs (time r s x)) hx
  have n : 0 < 2*r*s-(r+s)*x := by nlinarith
  have z := (sq_eq_sq_iff_eq_or_eq_neg.mp g).resolve_right (by linarith)
  rw [cut,div_eq_iff (by have := disc_pos hr hs (time r s x); positivity)]
  linarith

omit hr hs hx h0 in
theorem duality (r s x : ℝ) :
    barrier r s x + 2*time r s x*x = entropy r s x := by
  simp only [entropy,total,
    show x+(r-x)=r by ring,show x+(s-x)=s by ring]
  unfold barrier time
  ring

omit hr hs hx h0 in
/-- The hypergeometric entropy bound at each prescribed positive
mismatch x up to and including the independent mean. -/
theorem tilt {r s : ℕ} (hr : (0:ℝ) < r) (hs : (0:ℝ) < s)
    {c : ℝ} (hc : 1 < 2*c) (lt : c < 1)
    (cost : log ((r+s).choose r) ≤ c*total r s)
    (hx : 0 < x) (h0 : x ≤ r*s/((r:ℝ)+s)) :
    ∃ u : ℝ, 0 ≤ u ∧ log (mass r s c u) + 2*c*u*x ≤ c * entropy r s x := by
  obtain ⟨ht,ht'⟩ := parametrization hr hs hx h0
  refine ⟨time r s x,ht,?_⟩
  have h := above hr hs hc lt cost ht
  rw [ht'] at h
  rw [← duality]
  linarith only [h]

end
end Occupy

