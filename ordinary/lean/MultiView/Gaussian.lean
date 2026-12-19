module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Gaussian quadratic forms. The estimate is derived from the exact
normal integral with a second order logarithm bound. -/

namespace MultiView.Gaussian
open Real MeasureTheory ProbabilityTheory Finset Matrix
noncomputable section

theorem scalar_integral (x : ℝ) (hx : 0 < 1-2*x) :
    (∫ z, exp (x * z^2) ∂gaussianReal 0 1) = exp (-log (1-2*x)/2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have eq (z : ℝ) : gaussianPDFReal 0 1 z • exp (x*z^2) =
      (√(2*π))⁻¹ * exp (-((1-2*x)/2)*z^2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
      mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_gaussian]
  have hpi : 0 < 2*π := by positivity
  rw [show π / ((1 - 2*x)/2) = (2*π)/(1-2*x) by field_simp,
    sqrt_div hpi.le, ← mul_div_assoc, inv_mul_cancel₀ (sqrt_pos.2 hpi).ne',
    one_div, neg_div, exp_neg]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- Control the remainder uniformly on a small interval around zero. -/
theorem log_bound {x η : ℝ} (hη : η ≤ 1) (hx : |2*x| ≤ η/4) :
    -log (1-2*x)/2 ≤ x + (1+η)*x^2 := by
  have hh : |2*x| < 1 := by linarith
  have h := Real.abs_log_sub_add_sum_range_le hh 2
  norm_num [sum_range_succ] at h
  have hrem : |2*x|^3 / (1-|2*x|) ≤ 2*η*x^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-|2*x|), pow_succ, sq_abs]
    have hn := abs_nonneg (2*x)
    have hv : 0 ≤ η := by linarith
    have hc : 4*|2*x| ≤ 2*η*(1-|2*x|) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x)]
  norm_num at hrem
  linarith only [(abs_le.mp h).1, hrem]


variable {J : Type*} [Fintype J] [DecidableEq J] {B : Matrix J J ℝ}

open scoped RealInnerProductSpace

/-- Quadratic evaluation in ordinary coordinates. -/
def quad (B : Matrix J J ℝ) (x : EuclideanSpace ℝ J) : ℝ :=
  x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)

theorem eval_basis (h : B.IsHermitian) (x : J → ℝ) :
    quad B (∑ i, x i • h.eigenvectorBasis i) = ∑ i, h.eigenvalues i * (x i)^2 := by
  have direct (v : EuclideanSpace ℝ J) : quad B v = ⟪v, toEuclideanLin B v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = (B *ᵥ v.ofLp) ⬝ᵥ star v.ofLp
    rw [star_trivial, dotProduct_comm]
  have heig (i : J) : toEuclideanLin B (h.eigenvectorBasis i) =
      h.eigenvalues i • h.eigenvectorBasis i := by
    exact PiLp.ext (fun j => congrFun (h.mulVec_eigenvectorBasis i) j)
  rw [direct, map_sum, sum_inner]
  simp_rw [map_smul, heig, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  simp [mul_ite, pow_two, mul_assoc, mul_comm]

theorem trace_sq (h : B.IsHermitian) : (B*B).trace = ∑ i, h.eigenvalues i ^ 2 := by
  have hrepr := h.spectral_theorem
  calc
    _ = (Unitary.conjStarAlgAut ℝ (Matrix J J ℝ) h.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ h.eigenvalues) * diagonal (RCLike.ofReal ∘ h.eigenvalues))).trace := by
      rw [map_mul, ← hrepr]
    _ = _ := by
      rw [diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [Matrix.trace_diagonal, pow_two]

/-- Integral of the exponential of a Gaussian quadratic form, in the
orthonormal eigenbasis. -/
theorem quadratic_integral (h : B.IsHermitian) (t : ℝ)
    (hpos : ∀ i, 0 < 1 - 2 * (t * h.eigenvalues i)) :
    (∫ x, exp (t * quad B x) ∂stdGaussian (EuclideanSpace ℝ J)) =
      exp (∑ i, -log (1 - 2 * (t * h.eigenvalues i))/2) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis h.eigenvectorBasis,
    integral_map (by apply Measurable.aemeasurable; fun_prop) (by unfold quad dotProduct Matrix.mulVec; fun_prop)]
  simp_rw [eval_basis h, mul_sum, ← mul_assoc t, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (z : ℝ) => exp (t * h.eigenvalues i * z^2))]
  exact prod_congr rfl fun i _ => scalar_integral _ (hpos i)


/-- The centered test minus its variance penalty has exponential moment
at most one. The bounds explicitly expose the two matrix estimates needed. -/
theorem quadratic_moment (h : B.IsHermitian) {t η V : ℝ}
    (hη : η ≤ 1)
    (small : ∀ i, |2 * (t*h.eigenvalues i)| ≤ η/4)
    (size : (1+η)*t^2*(B*B).trace ≤ t*V/2) :
    let X := fun x => quad B x - B.trace - V/2
    Integrable (fun x => exp (t * X x)) (stdGaussian (EuclideanSpace ℝ J)) ∧
      mgf X (stdGaussian (EuclideanSpace ℝ J)) t ≤ 1 := by
  have hpos (i : J) : 0 < 1-2*(t*h.eigenvalues i) := by
    linarith [(abs_le.mp (small i)).2]
  let R := ∑ i, -log (1-2*(t*h.eigenvalues i))/2
  have hr : R ≤ t*B.trace + (1+η)*t^2*(B*B).trace := by
    rw [trace_sq h, h.trace_eq_sum_eigenvalues, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine (log_bound hη (small i)).trans (le_of_eq ?_)
    ring
  have eq : (∫ x, exp (t * (quad B x - B.trace - V/2)) ∂stdGaussian (EuclideanSpace ℝ J)) =
      exp (-(t*B.trace) - t*V/2 + R) := by
    have fn (x : EuclideanSpace ℝ J) :
        exp (t * (quad B x - B.trace - V/2)) =
        exp (-(t*B.trace) - t*V/2) * exp (t * quad B x) := by
      rw [← exp_add]; congr 1; ring
    simp_rw [fn]
    rw [integral_const_mul, quadratic_integral h t hpos, exp_add]
  constructor
  · exact Integrable.of_integral_ne_zero (eq ▸ (exp_pos _).ne')
  · change (∫ x, exp (t * (quad B x - B.trace - V/2)) ∂stdGaussian (EuclideanSpace ℝ J)) ≤ 1
    rw [eq, exp_le_one_iff]
    linarith

end
end MultiView.Gaussian
