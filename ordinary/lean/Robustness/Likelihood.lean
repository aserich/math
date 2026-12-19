module
public import Robustness.Rectangle

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Truncated exponential likelihood ratios. The proof uses only three
nearby values of the Laplace transform, never its derivatives. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a L t h z : ℝ}

def normalizer (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) :=
  ∫ x, exp (t*f x) ∂μ

structure Laplace (μ : Measure Ω) (f : Ω → ℝ) (t a h L : ℝ) : Prop where
  int : Integrable (fun x => exp (t*f x)) μ
  lo : exp ((a*t^2-h^2)*L) ≤ normalizer μ f t
  hi : normalizer μ f t ≤ exp ((a*t^2+h^2)*L)

theorem Laplace.pos (M : Laplace μ f t a h L) : 0 < normalizer μ f t :=
  (exp_pos _).trans_le M.lo

theorem Laplace.bounds (M : Laplace μ f t a h L) :
    (a*t^2-h^2)*L ≤ log (normalizer μ f t) ∧
    log (normalizer μ f t) ≤ (a*t^2+h^2)*L := by
  constructor
  · simpa only [log_exp] using log_le_log (exp_pos _) M.lo
  · simpa only [log_exp] using log_le_log M.pos M.hi

def density (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) (x : Ω) :=
  exp (t*f x - log (normalizer μ f t))

theorem Laplace.ratio (M : Laplace μ f t a h L) (x : Ω) :
    density μ f t x = exp (t*f x) / normalizer μ f t := by
  rw [density,exp_sub,exp_log M.pos]

theorem Laplace.integrable (M : Laplace μ f t a h L) :
    Integrable (density μ f t) μ := by
  simp_rw [funext M.ratio]
  exact M.int.div_const _

theorem Laplace.mass (M : Laplace μ f t a h L) :
    (∫ x, density μ f t x ∂μ) = 1 := by
  simp_rw [M.ratio]
  rw [integral_div]
  exact div_self M.pos.ne'

def loss (h L : ℝ) := exp (-h^2*L)

theorem loss_pos (h L : ℝ) : 0 < loss h L := exp_pos _

def credit (μ : Measure Ω) (f : Ω → ℝ) (t h L : ℝ) (x : Ω) :=
  max (density μ f t x -
    loss h L * (density μ f (t-h) x + density μ f (t+h) x)) 0

theorem credit_meas (μ : Measure Ω) (hf : Measurable f) (t h L : ℝ) :
    Measurable (credit μ f t h L) := by
  unfold credit density
  fun_prop

theorem credit_bounds (μ : Measure Ω) (f : Ω → ℝ) (t h L : ℝ) (x : Ω) :
    0 ≤ credit μ f t h L x ∧ credit μ f t h L x ≤ density μ f t x := by
  have hn : ∀ t, 0 ≤ density μ f t x := fun t => (exp_pos _).le
  exact ⟨le_max_right _ _,max_le (sub_le_self _
    (mul_nonneg (loss_pos h L).le (add_nonneg (hn _) (hn _)))) (hn _)⟩

structure Triple (μ : Measure Ω) (f : Ω → ℝ) (t h L : ℝ) : Prop where
  meas : Measurable f
  left : Laplace μ f (t-h) 2 h L
  mid : Laplace μ f t 2 h L
  right : Laplace μ f (t+h) 2 h L

theorem Triple.integrable (M : Triple μ f t h L) :
    Integrable (credit μ f t h L) μ := by
  apply M.mid.integrable.mono' (credit_meas _ M.meas _ _ _).aestronglyMeasurable
  filter_upwards with x
  have hW := credit_bounds μ f t h L x
  simpa only [Real.norm_eq_abs,abs_of_nonneg hW.1] using hW.2

theorem Triple.mean (M : Triple μ f t h L) :
    1-2*loss h L ≤ ∫ x, credit μ f t h L x ∂μ ∧
    (∫ x, credit μ f t h L x ∂μ) ≤ 1 := by
  have ih : Integrable (fun x => density μ f (t-h) x + density μ f (t+h) x) μ :=
    M.left.integrable.add M.right.integrable
  constructor
  · have le := integral_mono (M.mid.integrable.sub (ih.const_mul (loss h L)))
      M.integrable (fun x => le_max_left _ _)
    change (∫ x, density μ f t x - loss h L *
      (density μ f (t-h) x + density μ f (t+h) x) ∂μ) ≤ _ at le
    rw [integral_sub M.mid.integrable (ih.const_mul _),integral_const_mul,
      integral_add M.left.integrable M.right.integrable,M.left.mass,M.mid.mass,M.right.mass] at le
    linarith only [le]
  · exact (integral_mono M.integrable M.mid.integrable
      (fun x => (credit_bounds μ f t h L x).2)).trans_eq M.mid.mass


end
end RowLP.Stability

