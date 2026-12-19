module

public import Capacity.Bound
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory

/-!
Posterior biases can have arbitrary distributions on [-1,1].
A parity multiplies independent input biases. The entropy of this
product law has the series used by the parity theorem.
-/

@[expose] public section
namespace Capacity
open Real Set Filter
noncomputable section

abbrev Bias := Icc (-1:ℝ) 1
abbrev Law := ProbabilityMeasure Bias

def monomial (i : ℕ) (z : Bias) : ℝ := ((z:ℝ)^2)^(i+1)
def moment (μ : Law) (i : ℕ) : ℝ := ∫ z : Bias, monomial i z ∂(μ : Measure Bias)
def H (μ : Law) : ℝ := ∫ z : Bias, bits (z:ℝ) ∂(μ : Measure Bias)

theorem sq_bound (z : Bias) : (z:ℝ)^2 ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr z.property.1) (sub_nonneg.mpr z.property.2)]

theorem monomial_range (i : ℕ) (z : Bias) : monomial i z ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (sq_nonneg _) _, pow_le_one₀ (sq_nonneg _) (sq_bound z)⟩

theorem monomial_cont (i : ℕ) : Continuous (monomial i) :=
  (continuous_subtype_val.pow 2).pow (i+1)

theorem monomial_int (μ : Law) (i : ℕ) : Integrable (monomial i) (μ : Measure Bias) :=
  (monomial_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem moment_range (μ : Law) (i : ℕ) : moment μ i ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg (fun z ↦ (monomial_range i z).1)
  · have h := integral_mono (monomial_int μ i) (integrable_const (1:ℝ))
      (fun z ↦ (monomial_range i z).2)
    simpa [moment, integral_const] using h

theorem moment_jensen (μ : Law) (i k : ℕ) :
    (moment μ i)^k ≤ ∫ z : Bias, (monomial i z)^k ∂(μ : Measure Bias) := by
  apply (convexOn_pow (𝕜:=ℝ) k).map_integral_le (continuous_pow k).continuousOn
    isClosed_Ici _ (monomial_int μ i)
  · exact ((monomial_cont i).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact Eventually.of_forall (fun z ↦ (monomial_range i z).1)

theorem moment_control (μ : Law) : MomentControl (moment μ) where
  decreasing := by
    intro i j hij
    apply integral_mono (monomial_int μ j) (monomial_int μ i)
    intro z
    exact pow_le_pow_of_le_one (sq_nonneg _) (sq_bound z) (Nat.succ_le_succ hij)
  third := by
    simpa [monomial,moment] using moment_jensen μ 0 3
  sixth := by
    intro i
    refine (moment_jensen μ i 6).trans ?_
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with z
    unfold monomial
    rw [← pow_mul, show (i+1)*6 = 6*i+5+1 by omega]

/-- Integrating the complete binary entropy power series over any bias law. -/
theorem law_series (μ : Law) :
    HasSum (fun i ↦ coeff i * (1-moment μ i)) (H μ) := by
  let f := fun i z ↦ coeff i * (1 - monomial i z)
  have hc : ∀ i, Continuous (f i) := fun i ↦
    continuous_const.mul (continuous_const.sub (monomial_cont i))
  have hb : ∀ i z, ‖f i z‖ ≤ coeff i := by
    intro i z
    obtain ⟨h0,h1⟩ := monomial_range i z
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coeff_pos i).le (sub_nonneg.mpr h1))]
    exact mul_le_of_le_one_right (coeff_pos i).le (sub_le_self 1 h0)
  have he : HasSum (fun i ↦ ∫ z : Bias, f i z ∂(μ : Measure Bias)) (H μ) := by
    apply hasSum_integral_of_dominated_convergence (F:=f)
      (fun i _ ↦ coeff i) (fun i ↦ (hc i).aestronglyMeasurable)
      (fun i ↦ Eventually.of_forall (hb i)) (Eventually.of_forall (fun _ ↦ coeff_sum.summable))
      (integrable_const _) (Eventually.of_forall (fun z ↦ entropy_series z.property))
  apply he.congr_fun
  intro i
  unfold f moment
  rw [integral_const_mul, integral_sub (integrable_const _) (monomial_int μ i)]
  simp [integral_const]

def biasMul (p : Bias × Bias) : Bias :=
  ⟨(p.1:ℝ)*(p.2:ℝ), by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr p.1.property)).trans
      (abs_le.mpr p.2.property)⟩

theorem biasMul_cont : Continuous biasMul :=
  (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _

def merge (μ ν : Law) : Law :=
  ProbabilityMeasure.map (⟨(μ : Measure Bias).prod (ν : Measure Bias), inferInstance⟩ :
    ProbabilityMeasure (Bias × Bias)) biasMul

theorem moment_merge (μ ν : Law) (i : ℕ) :
    moment (merge μ ν) i = moment μ i * moment ν i := by
  unfold moment
  change (∫ z, monomial i z ∂(((μ : Measure Bias).prod (ν : Measure Bias)).map biasMul)) = _
  rw [integral_map biasMul_cont.measurable.aemeasurable (monomial_cont i).aestronglyMeasurable,
      ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [biasMul, monomial, mul_pow]

def identityLaw : Law := ⟨Measure.dirac (⟨1,by norm_num⟩:Bias), inferInstance⟩

def copies (μ : Law) : ℕ → Law
  | 0 => identityLaw
  | n+1 => merge (copies μ n) μ

theorem moment_copies (μ : Law) (n i : ℕ) : moment (copies μ n) i = moment μ i ^ n := by
  induction n with
  | zero =>
    rw [copies, pow_zero]
    unfold identityLaw moment
    rw [ProbabilityMeasure.coe_mk, integral_dirac]
    simp [monomial]
  | succ n ih => rw [copies, moment_merge, ih, pow_succ]

def parityH (μ ν : Law) (m n : ℕ) := H (merge (copies μ m) (copies ν n))

theorem parityH_series (μ ν : Law) (m n : ℕ) :
    HasSum (fun i ↦ coeff i * (1-moment μ i ^ m * moment ν i ^ n)) (parityH μ ν m n) := by
  simpa only [moment_merge, moment_copies, parityH] using
    law_series (merge (copies μ m) (copies ν n))

end
end Capacity

