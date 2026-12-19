module
public import Robustness.Band
public import Mathlib.Probability.Independence.Integration

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Bounds on the three kinds of entries in the second moment. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a L t h z : ℝ}

theorem Triple.product (M : Triple μ f (slope h) h L) (N : Triple μ g (slope h) h L)
    (hp : 0 < h) (hb : h ≤ 1/32) (hl : 0 ≤ L) :
    Integrable (fun x => credit μ f (slope h) h L x * credit μ g (slope h) h L x) μ := by
  apply N.integrable.bdd_mul M.integrable.aestronglyMeasurable
    (c:=(exp L)^2 * loss h L)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (credit_bounds _ _ _ _ _ _).1]
  exact M.cap hp hb hl x

theorem Triple.diagonal (M : Triple μ f (slope h) h L)
    (hp : 0 < h) (hb : h ≤ 1/32) (hl : 0 ≤ L) :
    (∫ x, credit μ f (slope h) h L x * credit μ f (slope h) h L x ∂μ) ≤
      (exp L)^2 * loss h L := by
  have hn := mul_nonneg (sq_nonneg (exp L)) (loss_pos h L).le
  apply (integral_mono (M.product M hp hb hl) (M.integrable.const_mul _)
    (fun x => mul_le_mul_of_nonneg_right (M.cap hp hb hl x)
      (credit_bounds μ f (slope h) h L x).1)).trans
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hn M.mean.2

theorem credit_pair (μ : Measure Ω) (f g : Ω → ℝ) (t h L : ℝ) (x : Ω) :
    credit μ f t h L x * credit μ g t h L x ≤ density μ f t x * density μ g t x :=
  mul_le_mul (credit_bounds _ _ _ _ _ _).2 (credit_bounds _ _ _ _ _ _).2
    (credit_bounds _ _ _ _ _ _).1 (exp_pos _).le

theorem Triple.shared (M : Triple μ f (slope h) h L)
    (N : Triple μ g (slope h) h L)
    (P : Laplace μ (fun x => f x + g x) (slope h) 5 h L)
    (hp : 0 < h) (hb : h ≤ 1/32) (hl : 0 ≤ L) :
    (∫ x, credit μ f (slope h) h L x * credit μ g (slope h) h L x ∂μ) ≤
      exp L * loss h L := by
  apply le_trans _ (M.pair_bound N P hp hb hl)
  refine integral_mono (M.product N hp hb hl) ?_ (credit_pair _ _ _ _ _ _)
  let t := slope h
  have he (x : Ω) : density μ f t x * density μ g t x =
      exp (t*(f x+g x)) / (normalizer μ f t * normalizer μ g t) := by
    rw [M.mid.ratio,N.mid.ratio,div_mul_div_comm,← exp_add,← mul_add]
  dsimp [t] at he
  simp_rw [he]
  exact P.int.div_const _

theorem Triple.independent (M : Triple μ f (slope h) h L)
    (N : Triple μ g (slope h) h L)
    (H : IndepFun f g μ) (hp : 0 < h) (hb : h ≤ 1/32) (hl : 0 ≤ L) :
    (∫ x, credit μ f (slope h) h L x * credit μ g (slope h) h L x ∂μ) ≤ 1 := by
  have ind : IndepFun (density μ f (slope h)) (density μ g (slope h)) μ := by
    apply H.comp (φ:=fun v => exp (slope h*v-log (normalizer μ f (slope h))))
      (ψ:=fun v => exp (slope h*v-log (normalizer μ g (slope h)))) <;> fun_prop
  have hf := M.mid.integrable
  have hg := N.mid.integrable
  apply (integral_mono (M.product N hp hb hl) (IndepFun.integrable_mul ind hf hg)
    (credit_pair _ _ _ _ _ _)).trans
  change (∫ x, (density μ f (slope h) * density μ g (slope h)) x ∂μ) ≤ 1
  rw [IndepFun.integral_mul_eq_mul_integral ind hf.aestronglyMeasurable hg.aestronglyMeasurable,
    M.mid.mass,N.mid.mass,one_mul]


end
end RowLP.Stability

