module

public import OddSpin.HjMGF

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

theorem normal_moments :
    Mean (fun x => x^2) 1 ∧ Mean (fun x => x^4) 3 := by
  have h0 : 0 ∈ interior (integrableExpSet (fun x : ℝ => x) normal) := by simp [normal]
  let E := fun t : ℝ => exp (t^2/2)
  have he (t : ℝ) : HasDerivAt E (t*E t) t := by
    unfold E
    convert ((((hasDerivAt_id' t).pow 2).div_const 2).exp) using 1
    norm_num;ring
  have h1 : deriv E = fun t => t * E t := funext (fun t => (he t).deriv)
  have h2 : deriv (fun t => t*E t) = fun t => (1+t^2)*E t := by
    ext t
    refine ((hasDerivAt_id' t).mul (he t)).deriv.trans ?_
    ring
  have h3 : deriv (fun t => (1+t^2)*E t) = fun t => (3*t+t^3)*E t := by
    ext t
    refine ((((hasDerivAt_id' t).pow 2).const_add 1).mul (he t)).deriv.trans ?_
    norm_num;ring
  have h4 : deriv (fun t => (3*t+t^3)*E t) 0 = 3 := by
    have hh := hasDerivAt_id' (0:ℝ)
    refine (((hh.const_mul 3).add (hh.pow 3)).mul (he 0)).deriv.trans ?_
    norm_num [E]
  have hw : mgf (fun x : ℝ => x) normal = E := by
    unfold E normal;rw [mgf_fun_id_gaussianReal];simp
  constructor
  · refine ⟨integrable_pow_of_mem_interior_integrableExpSet h0 2,?_⟩
    have hh := iteratedDeriv_mgf_zero h0 2
    rw [hw,iteratedDeriv_succ,iteratedDeriv_one,h1,h2] at hh
    simpa [E] using hh.symm
  · refine ⟨integrable_pow_of_mem_interior_integrableExpSet h0 4,?_⟩
    have hh := iteratedDeriv_mgf_zero h0 4
    rw [hw,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,
      h1,h2,h3,h4] at hh
    simpa using hh.symm

theorem hyp_slope {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  have h := positive_by_slope (f:=fun a => a*cosh a-sinh a) (by simp) (by
    intro a ha
    refine ⟨_, ((hasDerivAt_id' a).mul (Real.hasDerivAt_cosh a)).sub
      (Real.hasDerivAt_sinh a),?_⟩
    linarith [mul_nonneg ha (Real.sinh_nonneg_iff.mpr ha)]) hx
  exact sub_nonneg.mp h

theorem hyp_cubic {x : ℝ} (hx : 0 ≤ x) : (x-x^3/3)*cosh x ≤ sinh x := by
  have h := positive_by_slope (f:=fun a => sinh a-(a-a^3/3)*cosh a) (by simp) (by
    intro a ha
    have hh := hasDerivAt_id' a
    refine ⟨_, (Real.hasDerivAt_sinh a).sub
      ((hh.sub ((hh.pow 3).div_const 3)).mul (Real.hasDerivAt_cosh a)),?_⟩
    norm_num
    linarith [mul_le_mul_of_nonneg_left (hyp_slope ha) ha,
      mul_nonneg (pow_nonneg ha 3) (Real.sinh_nonneg_iff.mpr ha)]) hx
  exact sub_nonneg.mp h

theorem hyp_quartic (x : ℝ) : x^2/2-x^4/12 ≤ log (cosh x) := by
  have hh (t : ℝ) (ht : 0 ≤ t) : t^2/2-t^4/12 ≤ log (cosh t) := by
    have h := positive_by_slope (f:=fun a => log (cosh a)-(a^2/2-a^4/12)) (by simp) (by
      intro a ha
      have hd := hasDerivAt_id' a
      refine ⟨_, ((Real.hasDerivAt_cosh a).log (cosh_pos a).ne').sub
        (((hd.pow 2).div_const 2).sub ((hd.pow 4).div_const 12)),?_⟩
      norm_num
      linarith [(le_div_iff₀ (cosh_pos a)).mpr (hyp_cubic ha)]) ht
    exact sub_nonneg.mp h
  rcases le_total 0 x with h|h
  · exact hh _ h
  · simpa [show (-x)^4=x^4 by ring] using hh (-x) (by linarith)

theorem gaussian_quadratic {a : ℝ} (ha : 0 ≤ a) : g a ≤ a^2 := by
  have h := ((normal_moments.1.times a).minus (normal_moments.2.times (a^2/3))).le
    (Mean.logfield ha) (by
      intro x
      have h := hyp_quartic (√(2*a)*x)
      rw [mul_pow,mul_pow,show √(2*a)^4=(√(2*a)^2)^2 by ring,sq_sqrt (by positivity)] at h
      unfold field
      linarith)
  linarith

end
end OddSpin.HJ

