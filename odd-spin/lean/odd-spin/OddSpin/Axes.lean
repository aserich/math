module

public import OddSpin.Injective

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
A one-jump estimate for the Poisson shift, used to distinguish two
nearby mark laws without differentiating an infinite series.
-/

def left : Counts := (1,0)
def right : Counts := (0,1)

theorem unit_mass_left (a : ℝ≥0) :
    (law (a,0)).real {left} = Real.exp (-(a:ℝ)) * a := by
  rw [Measure.real_def, law, left, ← Set.singleton_prod_singleton, Measure.prod_prod,
      poissonMeasure_singleton, poissonMeasure_singleton]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-(a:ℝ)) * a)]

theorem unit_mass_right (a : ℝ≥0) :
    (law (0,a)).real {right} = Real.exp (-(a:ℝ)) * a := by
  rw [Measure.real_def, law, right, ← Set.singleton_prod_singleton, Measure.prod_prod,
      poissonMeasure_singleton, poissonMeasure_singleton]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-(a:ℝ)) * a)]

theorem shift_singleton {B : ℝ} {f : Counts → ℝ} (hf : ∀ n, |f n| ≤ B)
    (r : Rates) {p : Counts} (hp : size p = 1) :
    |shift r f 0 - f 0 - (f p-f 0)*(law r).real {p}| ≤
      2*B*((r.1:ℝ)+(r.2:ℝ)-(law r).real {p}) := by
  let z : Counts → ℝ := Set.indicator {p} 1
  have hi : Integrable z (law r) := (integrable_const (1:ℝ)).indicator (measurableSet_singleton p)
  have he : (∫ n, z n ∂law r) = (law r).real {p} := integral_indicator_one (measurableSet_singleton p)
  let w := fun n => f n - f 0 - (f p-f 0)*z n
  have hif : Integrable f (law r) := by simpa using shift_int hf r 0
  have hiw : Integrable w (law r) :=
    (hif.sub (integrable_const (f 0))).sub (hi.const_mul _)
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hf 0)
  have hj (n : Counts) : ‖w n‖ ≤ 2*B * (size n - z n) := by
    by_cases hn : n = p
    · simp [hn, w, z, hp]
    have hn' : z n = 0 := by simp [z, hn]
    rw [Real.norm_eq_abs]
    simp only [w, hn', mul_zero, sub_zero]
    by_cases hno : n = 0
    · simp [hno, size]
    have h := mul_le_mul_of_nonneg_left (one_le_size hno) (by positivity : 0 ≤ 2*B)
    linarith [abs_sub (f n) (f 0), hf n, hf 0]
  have hiw' : (∫ n, w n ∂law r) = shift r f 0 - f 0 - (f p-f 0)*(law r).real {p} := by
    unfold w
    rw [integral_sub (f := fun n => f n - f 0) (hif.sub (integrable_const _)) (hi.const_mul _),
      integral_sub hif (integrable_const _), integral_const_mul, he]
    simp [shift]
  rw [← hiw', ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ n, ‖w n‖ ∂law r := norm_integral_le_integral_norm _
    _ ≤ ∫ n, 2*B*(size n - z n) ∂law r :=
      integral_mono hiw.norm (((size_integrable r).sub hi).const_mul _) hj
    _ = _ := by rw [integral_const_mul,integral_sub (size_integrable r) hi, size_mean, he]

theorem shift_axes {B : ℝ} {f : Counts → ℝ} (hf : ∀ n, |f n| ≤ B)
    (hd : f right < f left) {a : ℝ≥0} (ha : 0 < (a:ℝ))
    (hs : (a:ℝ)*(f left-f right+4*B) < f left-f right) :
    shift (0,a) f 0 < shift (a,0) f 0 := by
  have hx := shift_singleton hf (a,0) (p := left) (by norm_num [size, left])
  have hy := shift_singleton hf (0,a) (p := right) (by norm_num [size, right])
  rw [unit_mass_left, NNReal.coe_zero, add_zero] at hx
  rw [unit_mass_right, NNReal.coe_zero, zero_add] at hy
  have hb : 0 ≤ B := (abs_nonneg _).trans (hf 0)
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(a:ℝ))) ha.le
  have hh := mul_le_mul_of_nonneg_left he
    (by linarith : 0 ≤ f left-f right+4*B)
  linarith [(abs_le.mp hx).1, (abs_le.mp hy).2, mul_lt_mul_of_pos_right hs ha]

end
end OddSpin.Join
