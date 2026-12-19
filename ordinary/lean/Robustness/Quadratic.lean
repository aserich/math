module
public import Robustness.Likelihood

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Two-sided control of a centered Gaussian quadratic form. -/

theorem log_lower {x η : ℝ} (hη : η ≤ 1) (hx : |2*x| ≤ η/4) :
    x + (1-η)*x^2 ≤ -log (1-2*x)/2 := by
  have hh : |2*x| < 1 := by linarith
  have he := Real.abs_log_sub_add_sum_range_le hh 2
  norm_num [sum_range_succ] at he
  have hrem : |2*x|^3 / (1-|2*x|) ≤ 2*η*x^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-|2*x|), pow_succ, sq_abs]
    have hn := abs_nonneg (2*x)
    have hv : 0 ≤ η := by linarith
    have hc : 4*|2*x| ≤ 2*η*(1-|2*x|) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x)]
  norm_num at hrem
  linarith only [(abs_le.mp he).2,hrem]

variable {J : Type*} [Fintype J] [DecidableEq J] {B : Matrix J J ℝ}
    {s t b h η a c L : ℝ}

theorem centered (H : B.IsHermitian) (hη : η ≤ 1)
    (small : ∀ i, |2 * (s*H.eigenvalues i)| ≤ η/4) :
    ∃ r : ℝ, (∫ x, exp (s * (quad B x - B.trace)) ∂stdGaussian (EuclideanSpace ℝ J)) =
      exp r ∧ (1-η)*s^2*frob B ≤ r ∧ r ≤ (1+η)*s^2*frob B := by
  have hpos (i : J) : 0 < 1-2*(s*H.eigenvalues i) := by
    linarith [(abs_le.mp (small i)).2]
  let R := ∑ i, -log (1-2*(s*H.eigenvalues i))/2
  have sym : Bᵀ = B := isHermitian_iff_isSymm.mp H
  refine ⟨R-s*B.trace,?_,?_,?_⟩
  · have fn (x : EuclideanSpace ℝ J) :
        exp (s * (quad B x - B.trace)) = exp (s * quad B x) / exp (s*B.trace) := by
      rw [mul_sub,exp_sub]
    simp_rw [fn]
    rw [integral_div,quadratic_integral H s hpos,exp_sub]
  · rw [le_sub_iff_add_le',← trace_frob sym,trace_sq H,H.trace_eq_sum_eigenvalues,
        Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [RCLike.ofReal_real_eq_id,id_eq]
    exact le_trans (le_of_eq (by ring)) (log_lower hη (small i))
  · rw [sub_le_iff_le_add',← trace_frob sym,trace_sq H,H.trace_eq_sum_eigenvalues,
        Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [RCLike.ofReal_real_eq_id,id_eq]
    exact (log_bound hη (small i)).trans (le_of_eq (by ring))

theorem error_factors (hn : 0 ≤ η) (hη : η ≤ 1) (he : 35*η ≤ h^2)
    (hc : 0 ≤ c) (hc' : c ≤ 5) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    c*t^2-h^2 ≤ (1-η)^3*(c*t^2) ∧ (1+η)^3*(c*t^2) ≤ c*t^2+h^2 := by
  have h2 := pow_le_pow_left₀ ht ht' 2
  have h3 : c*t^2 ≤ 5 := by nlinarith only [hc',h2,hc,mul_le_mul_of_nonneg_left h2 hc]
  have h4 : η^2 ≤ η := by nlinarith
  have h5 : η^3 ≤ η := by nlinarith only [mul_le_mul_of_nonneg_right h4 hn,h4]
  have h6 : (1+η)^3 ≤ 1+7*η := by linarith only [h4,h5]
  have h7 : 1-7*η ≤ (1-η)^3 := by nlinarith only [hn,h5,sq_nonneg η]
  have hn' : 0 ≤ c*t^2 := by positivity
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left h3 hn,mul_le_mul_of_nonneg_right h7 hn']
  · linarith only [he,mul_le_mul_of_nonneg_left h3 hn,mul_le_mul_of_nonneg_right h6 hn']


theorem spectral_test (H : B.IsHermitian) (hn : 0 ≤ η) (hη : η ≤ 1) (he : 35*η ≤ h^2)
    (hc : 0 ≤ c) (hc' : c ≤ 5) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : 0 ≤ L) (scaled : b^2 * a = L)
    (small : ∀ i, |2 * (t*b*H.eigenvalues i)| ≤ η/4)
    (lo : (1-η)^2 * (c*a) ≤ frob B) (hi : frob B ≤ (1+η)^2 * (c*a)) :
    Laplace (stdGaussian (EuclideanSpace ℝ J)) (fun x => b*(quad B x - B.trace)) t c h L := by
  obtain ⟨r,er,hr,hr'⟩ := centered H hη small
  have eq : normalizer (stdGaussian (EuclideanSpace ℝ J)) (fun x => b*(quad B x - B.trace)) t =
      exp r := by
    unfold normalizer
    simp_rw [← mul_assoc t]
    exact er
  obtain ⟨h1,h2⟩ := error_factors hn hη he hc hc' ht ht'
  refine ⟨Integrable.of_integral_ne_zero (show normalizer _ _ _ ≠ 0 from
    ne_of_eq_of_ne eq (exp_pos _).ne'),?_,?_⟩
  · rw [eq,exp_le_exp]
    calc
      _ ≤ (1-η)^3*(c*t^2) * L := mul_le_mul_of_nonneg_right h1 hl
      _ = (1-η)*(t*b)^2*((1-η)^2 * (c*a)) := by rw [← scaled];ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left lo
        (mul_nonneg (sub_nonneg.mpr hη) (sq_nonneg _))).trans hr
  · rw [eq,exp_le_exp]
    calc
      _ ≤ (1+η)*(t*b)^2*((1+η)^2 * (c*a)) := hr'.trans (mul_le_mul_of_nonneg_left hi (by positivity))
      _ = (1+η)^3*(c*t^2) * L := by rw [← scaled];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hl

end
end RowLP.Stability

