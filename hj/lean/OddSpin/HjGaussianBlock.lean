module

public import OddSpin.HjProfile
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

/-! Each pattern needs only its own Gaussian marginal law. -/
abbrev Noise (m : ℕ) := ℝ × (Fin m → ℝ)
def law (m : ℕ) : Measure (Noise m) :=
  normal.prod (Measure.pi (fun _ : Fin m => normal))
instance (m : ℕ) : IsProbabilityMeasure (law m) := by unfold law; infer_instance

def logWeight (N : ℕ) (b x v : ℝ) {m : ℕ} (z : Noise m) : ℝ :=
  N*score b x v + √(2*N*variancePart b x v)*z.1 +
  ∑ j : Fin m, log (field (b*x) (z.2 j))

def powered (N : ℕ) (b x v : ℝ) {m : ℕ} (z : Noise m) : ℝ :=
  exp (logWeight N b x v z * rate b)

variable {m N : ℕ} {b x v : ℝ}

theorem powered_eq (N : ℕ) (b x v : ℝ) :
    (powered N b x v : Noise m → ℝ) =
    (fun z => exp (N*score b x v*rate b) *
      (exp ((rate b*√(2*N*variancePart b x v))*z.1) *
        ∏ j : Fin m, oneMoment (b*x) (rate b) (z.2 j))) := by
  ext z
  unfold powered logWeight oneMoment
  rw [← exp_sum,←Finset.sum_mul,←exp_add,←exp_add]
  congr 1;ring

theorem powered_int (N m : ℕ) (hb : Small b) (hx : 0 ≤ x) (v : ℝ) :
    Integrable (powered N b x v) (law m) := by
  rw [powered_eq]
  have hi := one_int (mul_nonneg hb.pos.le hx) hb.rate_pos.le hb.rate_one
  have hp := Integrable.fintype_prod (μ:=fun _ : Fin m => normal)
      (f:=fun _ => oneMoment (b*x) (rate b)) (fun _ => hi)
  exact ((Mean.exp_linear _).integ.mul_prod hp).const_mul _

theorem expectation (N m : ℕ) (b x v : ℝ) :
    (∫ z, powered N b x v z ∂law m) =
    exp (N*score b x v*rate b) *
      (exp ((rate b*√(2*N*variancePart b x v))^2/2) *
        (∫ z, oneMoment (b*x) (rate b) z ∂normal)^m) := by
  rw [powered_eq,integral_const_mul]
  unfold law
  rw [integral_prod_mul (fun u : ℝ => exp ((rate b*√(2*N*variancePart b x v))*u))
    (fun z : Fin m → ℝ => ∏ j, oneMoment (b*x) (rate b) (z j)),
    (Mean.exp_linear _).val,
    integral_fintype_prod_eq_prod (fun _ : Fin m => oneMoment (b*x) (rate b))]
  simp

theorem pattern_estimate (hb : Small b) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hm : (m:ℝ) = N*(1-occupied b x v)) :
    (∫ z, powered N b x v z ∂law m) ≤
      exp (N*rate b*(1+2800*rate b-rate b*(x+v))) := by
  have he := step_bound hb hx hv
  have hp : 0 ≤ ∫ z, oneMoment (b*x) (rate b) z ∂normal :=
    integral_nonneg (fun _ => (exp_pos _).le)
  rw [expectation]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp he m) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
    mul_pow,Real.sq_sqrt (mul_nonneg (by positivity) (variance_pos hx hv)),hm]
  have ht := mul_le_mul_of_nonneg_left (profile hb hx hv)
     (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hb.rate_pos.le)
  unfold bound at ht
  linarith

end
end OddSpin.HJ

