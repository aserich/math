module
public import Robustness.Likelihood

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Locate the mass of a tilt using its two neighbours. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a L t h z : ℝ}

theorem Triple.band (M : Triple μ f t h L) (hp : 0 < h) {x : Ω}
    (hw : 0 < credit μ f t h L x) :
    (4*t-5*h)*L < f x ∧ f x < (4*t+5*h)*L := by
  have he : loss h L * (density μ f (t-h) x + density μ f (t+h) x) < density μ f t x := by
    exact sub_pos.mp ((lt_max_iff.mp hw).resolve_right (lt_irrefl _))
  have hs : loss h L * density μ f (t-h) x < density μ f t x :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (exp_pos _).le) (loss_pos h L).le) he
  have hu : loss h L * density μ f (t+h) x < density μ f t x :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (exp_pos _).le) (loss_pos h L).le) he
  rw [loss,density,density,← exp_add,exp_lt_exp] at hs hu
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hs,M.left.bounds.2,M.mid.bounds.1]
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hu,M.right.bounds.2,M.mid.bounds.1]

def slope (h : ℝ) := 1-4*h

theorem slope_range (hp : 0 < h) (hb : h ≤ 1/32) :
    0 < slope h - h ∧ 0 < slope h ∧ 0 < slope h + h ∧ slope h + h < 1 := by
  unfold slope
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem Triple.detect {x : Ω} (M : Triple μ f (slope h) h L)
    (hp : 0 < h) (hz : 16*h ≤ z) (hl : 0 ≤ L)
    (hw : 0 < credit μ f (slope h) h L x) :
    4*(1-z)*L < f x := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hl) (M.band hp hw).1
  unfold slope
  linarith

theorem Triple.cap (M : Triple μ f (slope h) h L)
    (hp : 0 < h) (hb : h ≤ 1/32) (hl : 0 ≤ L) (x : Ω) :
    credit μ f (slope h) h L x ≤ (exp L)^2 * loss h L := by
  by_cases hw : 0 < credit μ f (slope h) h L x
  · apply (credit_bounds μ f (slope h) h L x).2.trans
    rw [density,loss,← exp_nat_mul,← exp_add,exp_le_exp]
    norm_num
    have h1 : slope h*(4*slope h+5*h) - (2*(slope h)^2-h^2) ≤ 2-h^2 := by
      unfold slope
      nlinarith only [hp,mul_le_mul_of_nonneg_right hb hp.le]
    linarith only [mul_le_mul_of_nonneg_left (M.band hp hw).2.le
      (slope_range hp hb).2.1.le,M.mid.bounds.1,mul_le_mul_of_nonneg_right h1 hl]
  · exact (not_lt.mp hw).trans (mul_nonneg (sq_nonneg _) (loss_pos h L).le)

theorem Triple.pair_bound (M : Triple μ f (slope h) h L)
    (N : Triple μ g (slope h) h L)
    (P : Laplace μ (fun x => f x + g x) (slope h) 5 h L)
    (hp : 0 < h) (hb : h ≤ 1/32) (hl : 0 ≤ L) :
    (∫ x, density μ f (slope h) x * density μ g (slope h) x ∂μ) ≤
      exp L * loss h L := by
  let t := slope h
  have he (x : Ω) : density μ f t x * density μ g t x =
      exp (t*(f x+g x)) * exp (-(log (normalizer μ f t) + log (normalizer μ g t))) := by
    rw [density,density,← exp_add,← exp_add]
    congr 1
    ring
  dsimp [t] at he
  simp_rw [he]
  rw [integral_mul_const,loss,← exp_add]
  apply (mul_le_mul_of_nonneg_right P.hi (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have h1 : (slope h)^2 + 3*h^2 ≤ 1-h^2 := by
    unfold slope
    nlinarith only [hp,mul_le_mul_of_nonneg_right hb hp.le]
  linarith only [M.mid.bounds.1,N.mid.bounds.1,mul_le_mul_of_nonneg_right h1 hl]


end
end RowLP.Stability

