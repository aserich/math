module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

/-! Bounds used in the one-dimensional Gaussian calculation. -/

theorem positive_by_slope {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ x : ℝ, 0 ≤ x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hd : DifferentiableOn ℝ f (Set.Ici (0:ℝ)) := fun a ha =>
    (hf a ha).choose_spec.1.differentiableAt.differentiableWithinAt
  have hm : MonotoneOn f (Set.Ici (0:ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro a ha
    obtain ⟨d,h,h'⟩ := hf a (interior_subset ha)
    rwa [h.deriv]
  have hc := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rwa [h0] at hc

theorem log_four {x : ℝ} (hx : 0 ≤ x) :
    x-x^2/2+x^3/3-x^4/4 ≤ log (1+x) := by
  have h := positive_by_slope
    (f:=fun a => log (1+a) - (a-a^2/2+a^3/3-a^4/4)) (by simp) (by
      intro a ha
      have hh := hasDerivAt_id' a
      have hp : 0 < 1+a := by linarith
      refine ⟨_, ((hh.const_add 1).log hp.ne').sub
        (((hh.sub ((hh.pow 2).div_const 2)).add ((hh.pow 3).div_const 3)).sub
          ((hh.pow 4).div_const 4)),?_⟩
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp
      nlinarith [show 0 ≤ a^4 by positivity]) hx
  exact sub_nonneg.mp h

theorem log_three {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3 := by
  have h := positive_by_slope
    (f:=fun a => (a-a^2/2+a^3/3)-log (1+a)) (by simp) (by
      intro a ha
      have hh := hasDerivAt_id' a
      have hp : 0 < 1+a := by linarith
      refine ⟨_, ((hh.sub ((hh.pow 2).div_const 2)).add
        ((hh.pow 3).div_const 3)).sub ((hh.const_add 1).log hp.ne'),?_⟩
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp
      nlinarith [show 0 ≤ a^3 by positivity]) hx
  exact sub_nonneg.mp h

theorem log_two {x : ℝ} (hx : 0 ≤ x) :
    x-x^2/2 ≤ log (1+x) := by
  have h := positive_by_slope
    (f:=fun a => log (1+a) - (a-a^2/2)) (by simp) (by
      intro a ha
      have hh := hasDerivAt_id' a
      have hp : 0 < 1+a := by linarith
      refine ⟨_, ((hh.const_add 1).log hp.ne').sub
        (hh.sub ((hh.pow 2).div_const 2)),?_⟩
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp
      nlinarith) hx
  exact sub_nonneg.mp h

theorem exp_frac_tangent {z r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    exp (z*r) ≤ 1+r*(exp z-1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ z)
    (show 0 ≤ 1-r by linarith) hr (show 1-r+r=1 by ring)
  simp only [smul_eq_mul,exp_zero,mul_zero,zero_add,mul_one] at h
  rw [mul_comm z]
  linarith

theorem fractional {x r : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    exp (log x*r) ≤ 1+r*log x+r^2*(x-1) := by
  have h := positive_by_slope
    (f:=fun a => 1+r*a+r^2*(exp a-1)-exp (a*r)) (by simp) (by
      intro a ha
      have hh := hasDerivAt_id' a
      refine ⟨_, (((hh.const_mul r).const_add 1).add
        ((hh.exp.sub_const 1).const_mul (r^2))).sub (hh.mul_const r).exp,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left (exp_frac_tangent (z:=a) hr hr') hr,
                 sq_nonneg r]) (Real.log_nonneg hx)
  rw [Real.exp_log (by linarith : 0 < x)] at h
  exact sub_nonneg.mp h

theorem y_bounds {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    a ≤ exp a - 1 ∧ exp a - 1 ≤ 2*a := by
  refine ⟨by linarith [Real.add_one_le_exp a],?_⟩
  have hu := Real.add_one_le_exp (-a)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hu
  nlinarith [mul_le_mul_of_nonneg_right ha' (show 0 ≤ exp a-1 by
    linarith [Real.add_one_le_exp a])]

end
end OddSpin.HJ

