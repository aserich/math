module

public import OddSpin.Spread

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-!
# The elasticity test for the first nontrivial cut

Differentiate with respect to the Gaussian scale. This gives the
strict increase of -v Q''(v)/Q'(v) without a Fourier transform.
-/

def χ (x : ℝ) := x*tanh x
def P (x : ℝ) := sech x^3
def A (v : ℝ) := H v P 0
def B (v : ℝ) := H v (fun x => P x*χ x) 0
def elasticity (v : ℝ) := v/2 + 3/2 * (B v/A v)

lemma P_pos (x : ℝ) : 0 < P x := pow_pos (sech_pos _) _
lemma egP : EG P := eg_sech.pow 3
lemma egχ : EG χ := eg_id.mul terminal.egu

lemma tanh_mono : Monotone tanh := monotone_of_hasDerivAt_nonneg tanh_deriv tanh_curv
lemma tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by simpa using tanh_mono hx
lemma tanh_one : 0 < tanh 1 := by
  rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr zero_lt_one) (cosh_pos 1)

lemma χ_abs (x : ℝ) : χ |x| = χ x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,χ,χ,tanh_neg]; ring

lemma χ_order (x y : ℝ) (h : |x| ≤ |y|) : χ x ≤ χ y := by
  rw [← χ_abs x,← χ_abs y]
  exact mul_le_mul h (tanh_mono h) (tanh_nonneg (abs_nonneg _)) (abs_nonneg _)

lemma P_deriv (x : ℝ) : HasDerivAt P (-3*(P x*tanh x)) x := by
  unfold P
  convert (sech_deriv x).pow 3 using 1
  ring

lemma A_pos (t : ℝ) : 0 < A t := H_pos _ _ egP P_pos

lemma A_cont : Continuous A :=
  continuous_iff_continuousAt.mpr fun _ => H_cont_at egP continuousAt_id continuousAt_const

lemma B_cont : Continuous B :=
  continuous_iff_continuousAt.mpr fun _ => H_cont_at (egP.mul egχ) continuousAt_id continuousAt_const

lemma elasticity_cont : Continuous elasticity :=
  (continuous_id.div_const _).add (continuous_const.mul (B_cont.div A_cont (fun t => (A_pos t).ne')))

@[simp] lemma elasticity_zero : elasticity 0 = 0 := by simp [elasticity,A,B,χ]

lemma elasticity_mono : StrictMonoOn elasticity (Ioi 0) := by
  intro x hx y _ hxy
  have hh : B x/A x < B y/A y :=
    spread hx hxy egχ egP P_pos χ_order (by simpa [χ] using tanh_one)
  unfold elasticity; linarith

lemma elasticity_lower (t : ℝ) : t/2 ≤ elasticity t := by
  have h : 0 ≤ B t := by
    apply integral_nonneg
    intro z
    apply mul_nonneg (P_pos _).le
    simpa [show χ 0 = 0 by simp [χ]] using χ_order 0 (0+√t*z) (by rw [abs_zero]; exact abs_nonneg _)
  unfold elasticity
  have := A_pos t
  exact le_add_of_nonneg_right (by positivity)

variable {t : ℝ}

lemma A_deriv (ht : 0 < t) : HasDerivAt A (-3*B t/(2*t)) t := by
  have hu : EG (fun x => -3*(P x*tanh x)) := (eg_const _).mul (egP.mul terminal.egu)
  have h := (scale_deriv egP hu P_deriv (√t) 0).comp t (hasDerivAt_sqrt ht.ne')
  convert h using 1
  · rfl
  have hs := sqrt_pos.mpr ht
  let f := fun z => z * (-3 * (P (0+√t*z)*tanh (0+√t*z)))
  have he : (-3)*B t = √t * ∫ z, f z ∂normal 1 := by
    unfold B H
    rw [← integral_const_mul,← integral_const_mul]
    congr 1
    funext z
    unfold f χ; ring
  rw [he]
  change √t * (∫ z, f z ∂normal 1) / (2*t) = (∫ z, f z ∂normal 1)*(1/(2*√t))
  field_simp
  rw [sq_sqrt ht.le,mul_comm]

lemma qd_deriv (ht : 0 < t) :
    HasDerivAt qd (-(elasticity t/t)*qd t) t := by
  have h := (((hasDerivAt_id' t).div_const 2).neg.exp).mul (A_deriv ht)
  have h' : HasDerivAt (fun s => exp (-(s/2))*A s) (-(elasticity t/t)*qd t) t := by
    convert h using 1
    rw [qd_formula ht.le]
    change -(elasticity t/t)*(exp (-(t/2))*A t) =
      exp (-(t/2)) * -(1/2) * A t + exp (-(t/2)) * (-3*B t/(2*t))
    unfold elasticity
    have := A_pos t
    field_simp
    ring
  exact h'.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun _ h => qd_formula h.le)

end
end OddSpin.Heat
