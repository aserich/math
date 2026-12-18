module
public import Dilute.Estimates
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {a : ℝ}

/-- Strict version of the scaling bound on the positive half-line.
Unlike binary KL, phi about one has a nonzero cubic term. -/
theorem phi_strict (ha : a ∈ Set.Ioo (0:ℝ) 1) : a^2 * phi (1+a) < phi (1+a^2) := by
  let f := fun t => phi (1+a*t) - a^2 * phi (1+t)
  have hc : Continuous f :=
    (phi_ct.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (phi_ct.comp (continuous_const.add continuous_id)))
  have ha0 := ha.1
  have hh : f 0 < f a := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) hc.continuousOn ?_
      (Set.left_mem_Icc.mpr ha0.le) (Set.right_mem_Icc.mpr ha0.le) ha0
    rw [interior_Icc]
    intro x hx
    have hx0 := hx.1
    have h1 : 0 < 1+x := by linarith
    have h2 : 0 < 1+a*x := by positivity
    have hp := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr h1)
      (Set.mem_Ioi.mpr zero_lt_one) (by linarith) ha0 (sub_pos.mpr ha.2) (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul, log_one,mul_zero,add_zero,
      show a * (1+x)+(1-a)*1 = 1+a*x by ring] at hp
    have I := hasDerivAt_id' x
    have hf := ((dphi h2).comp x ((I.const_mul a).const_add 1)).sub
      (((dphi h1).comp x (I.const_add 1)).const_mul (a^2))
    rw [show deriv f x = _ from hf.deriv]
    linarith [mul_lt_mul_of_pos_left hp ha0]
  have h0 : f 0 = 0 := by norm_num [f,phi]
  rw [h0] at hh
  simpa only [f,← sq] using sub_pos.mp hh

theorem phi_pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < phi (1+x) := by
  refine lt_of_lt_of_le ?_ (phi_lo hx.1.le)
  nlinarith [mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2),sq_pos_of_pos hx.1]

theorem strictly_below (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    phi (1+a) / phi (1+a^2) < 1/a^2 := by
  have hp := phi_pos (x:=a^2) ⟨sq_pos_of_pos ha.1,pow_lt_one₀ ha.1.le ha.2 (by decide)⟩
  rw [div_lt_div_iff₀ hp (sq_pos_of_pos ha.1),one_mul,mul_comm]
  exact phi_strict ha

end
end Selection.Dilute
