module
public import Selection.Checks
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Integrate a pointwise derivative bound. No smoothness at the endpoints is needed. -/
theorem rise {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (c : ContinuousOn f (Set.Icc a b))
    (p : ∀ x ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) c _ _ (Set.left_mem_Icc.mpr h)
    (Set.right_mem_Icc.mpr h) h
  · rw [interior_Icc]
    intro x hx
    obtain ⟨d,r,-⟩ := p x hx
    exact r.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨d,r,hd⟩ := p x hx
    rwa [r.deriv]

theorem dphi {x : ℝ} (h : 0 < x) : HasDerivAt phi (log x) x := by
  have H := (((hasDerivAt_id' x).mul (Real.hasDerivAt_log h.ne')).sub (hasDerivAt_id' x)).add_const 1
  rw [one_mul,mul_inv_cancel₀ h.ne',add_sub_cancel_right] at H
  exact H

theorem lo_log {x : ℝ} (hx : 0 ≤ x) : x - x^2/2 ≤ log (1+x) := by
  have m : (fun t => log (1+t) - (t-t^2/2)) 0 ≤
      (fun t => log (1+t) - (t-t^2/2)) x := by
    refine rise (f:=fun t => log (1+t) - (t-t^2/2)) hx ?_ ?_
    · exact ((continuousOn_const.add continuousOn_id).log (fun y hy => by
        dsimp; linarith [hy.1])).sub (by fun_prop)
    intro y hy
    have h : 0 < 1+y := by linarith [hy.1]
    have I := hasDerivAt_id' y
    refine ⟨_, ((I.const_add 1).log h.ne').sub (I.sub ((I.pow 2).div_const 2)), ?_⟩
    dsimp
    field_simp
    nlinarith [sq_nonneg y]
  simpa using m

theorem hi_log {x : ℝ} (hx : 0 ≤ x) : log (1+x) ≤ x - x^2/2 + x^3/3 := by
  have m : (fun t => t-t^2/2+t^3/3 - log (1+t)) 0 ≤
      (fun t => t-t^2/2+t^3/3 - log (1+t)) x := by
    refine rise (f:=fun t => t-t^2/2+t^3/3 - log (1+t)) hx ?_ ?_
    · exact ContinuousOn.sub (by fun_prop)
        ((continuousOn_const.add continuousOn_id).log (fun y hy => by
          dsimp; linarith [hy.1]))
    intro y hy
    have h : 0 < 1+y := by linarith [hy.1]
    have I := hasDerivAt_id' y
    refine ⟨_, ((I.sub ((I.pow 2).div_const 2)).add ((I.pow 3).div_const 3)).sub
        ((I.const_add 1).log h.ne'),?_⟩
    dsimp
    field_simp
    nlinarith [pow_nonneg hy.1.le 3]
  simpa using m

theorem phi_lo {x : ℝ} (hx : 0 ≤ x) : x^2/2-x^3/6 ≤ phi (1+x) := by
  let f := fun t => phi (1+t) - (t^2/2-t^3/6)
  have m : f 0 ≤ f x := by
    refine rise (f:=f) hx ?_ ?_
    · exact (phi_ct.comp (continuous_const.add continuous_id) |>.continuousOn).sub (by fun_prop)
    intro y hy
    have I := hasDerivAt_id' y
    have h : 0 < 1+y := by linarith [hy.1]
    refine ⟨_, ((dphi h).comp y (I.const_add 1)).sub
        (((I.pow 2).div_const 2).sub ((I.pow 3).div_const 6)),?_⟩
    dsimp
    linarith [lo_log hy.1.le]
  have z : f 0 = 0 := by norm_num [f,phi]
  rw [z] at m
  exact sub_nonneg.mp m

theorem phi_hi {x : ℝ} (hx : 0 ≤ x) : phi (1+x) ≤ x^2/2-x^3/6+x^4/12 := by
  let f := fun t => t^2/2-t^3/6+t^4/12 - phi (1+t)
  have m : f 0 ≤ f x := by
    refine rise (f:=f) hx ?_ ?_
    · exact ContinuousOn.sub (by fun_prop)
        (phi_ct.comp (continuous_const.add continuous_id)).continuousOn
    intro y hy
    have I := hasDerivAt_id' y
    have h : 0 < 1+y := by linarith [hy.1]
    refine ⟨_, ((((I.pow 2).div_const 2).sub ((I.pow 3).div_const 6)).add
        ((I.pow 4).div_const 12)).sub ((dphi h).comp y (I.const_add 1)),?_⟩
    dsimp
    linarith [hi_log hy.1.le]
  have z : f 0 = 0 := by norm_num [f,phi]
  rw [z] at m
  exact sub_nonneg.mp m

theorem phi_sq {x : ℝ} (hx : 0 < 1+x) : phi (1+x) ≤ x^2 := by
  have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) hx.le
  unfold phi
  linarith

end
end Selection.Dilute
