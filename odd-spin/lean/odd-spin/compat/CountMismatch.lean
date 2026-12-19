-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Successes

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Counts

lemma bin_abs_sq {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (n : ℕ) (g : ℕ → ℝ) :
    (bin r n (fun k => |g k|))^2 ≤ bin r n (fun k => (g k)^2) := by
  induction n generalizing g with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin,bin]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih (fun k => g (k+1))) hr)
      (mul_le_mul_of_nonneg_left (ih g) (sub_nonneg.mpr hs)))
    generalize bin r n (fun k => |g (k+1)|) = x
    generalize bin r n (fun k => |g k|) = y
    nlinarith [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hs)) (sq_nonneg (x-y))]

lemma bin_ineq {r A B : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (n : ℕ)
    (f g : ℕ → ℝ) (h : ∀ k, |f k| ≤ A + B*g k) :
    |bin r n f| ≤ A + B*bin r n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [bin,bin]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hs)]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun k => f (k+1)) (fun k => g (k+1)) (fun k => h _)) hr)
      (mul_le_mul_of_nonneg_left (ih _ _ h) (sub_nonneg.mpr hs))).trans (le_of_eq ?_)
    ring

lemma count_gap (m : ℝ≥0) : (∫ k : ℕ, |(k:ℝ) - m| ∂poissonMeasure m) ≤ √(m:ℝ) := by
  have hn := poisson_memLp_lipschitz m (f := fun n => (n:ℝ))
    (show (0:ℝ) ≤ 1 by norm_num) (fun _ _ => by simp)
  have he := integral_deviation_le_sqrt_variance _ hn
  rw [variance_eq_integral hn.aemeasurable,poisson_mean,poisson_variance] at he
  exact he

lemma expected_gap {B : ℝ} (m : ℝ≥0) (f : ℕ → ℝ) (hb : 0 ≤ B)
    (hf : ∀ k l, |f k-f l| ≤ B*|(k:ℝ)-l|) (k : ℕ) :
    |(∫ n, f n ∂poissonMeasure m) - f k| ≤ B*√(m:ℝ) + B*|(k:ℝ)-m| := by
  let μ := poissonMeasure m
  have hi := (poisson_memLp_lipschitz m hb hf).integrable (by norm_num)
  have hc : Integrable (fun n : ℕ => |(n:ℝ)-m|) μ :=
    ((poisson_integrable_count m).sub (integrable_const _)).abs
  have he : (∫ n, f n ∂μ) - f k = ∫ n, f n - f k ∂μ := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul]
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hc.const_mul B).add (integrable_const (B*|(k:ℝ)-m|))) ?_).trans ?_
  · apply ae_of_all
    intro n
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs,← mul_add,abs_sub_comm (k:ℝ)]
    exact (hf n k).trans (mul_le_mul_of_nonneg_left (abs_sub_le ..) hb)
  · simp only [Pi.add_apply]
    rw [integral_add (hc.const_mul B) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,smul_eq_mul,one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (count_gap m) hb) _

lemma bin_poisson {r B : ℝ} (n : ℕ) (hr : 0 ≤ r) (hs : r ≤ 1) (m : ℝ≥0)
    (hm : (m:ℝ) = n*r) (f : ℕ → ℝ) (hb : 0 ≤ B)
    (hf : ∀ k l, |f k-f l| ≤ B*|(k:ℝ)-l|) :
    |(∫ k, f k ∂poissonMeasure m) - bin r n f| ≤ 2*B*√(m:ℝ) := by
  have hv := bin_abs_sq hr hs n (fun k => (k:ℝ)-m)
  rw [bin_var,← hm,sub_self] at hv
  have hu := Real.le_sqrt_of_sq_le (hv.trans (show
    (m:ℝ)*(1-r)+(0:ℝ)^2 ≤ m by nlinarith [mul_nonneg m.coe_nonneg hr]))
  have he := bin_ineq hr hs n _ _ (expected_gap m f hb hf)
  rw [bin_sub,bin_const] at he
  exact he.trans (by linarith [mul_le_mul_of_nonneg_left hu hb])

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
