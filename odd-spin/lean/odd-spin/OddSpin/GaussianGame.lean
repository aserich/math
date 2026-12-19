module
public import OddSpin.ClockLaw

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica Clock

/-! # Comparison game and the linear part of its time change -/

def charge (k : ℕ) (c : ℝ) (q w : ℝ → ℝ) (t : ℝ) :=
  c*q t*w t - c/(k+1)*q t^(k+1)
def model (k : ℕ) (c : ℝ) (q w : ℝ → ℝ) :=
  site c (law 1 c w) - c/2 + (∫ t, charge k c q w t ∂unit)/2

variable {k : ℕ} {c : ℝ} {q r w : ℝ → ℝ}

lemma charge_meas (k : ℕ) (c : ℝ) (h : Profile q) (g : Profile w) :
    Measurable (charge k c q w) :=
  ((measurable_const.mul h.meas).mul g.meas).sub
    (measurable_const.mul (h.meas.pow_const _))

lemma charge_int (k : ℕ) (c : ℝ) (h : Profile q) (g : Profile w) :
    Integrable (charge k c q w) unit :=
  ((h.mean.const_mul c).mul_bdd g.meas.aestronglyMeasurable (c:=1)
    (Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (g.abs t))).sub
    (((h.powers (k+1)).mean).const_mul _)

lemma law_pow (k : ℕ) (c : ℝ) (q : ℝ → ℝ) :
    law 1 c (fun t => q t^k) = law k c q := by unfold law levels; simp

lemma charge_pow (k : ℕ) (c : ℝ) (q : ℝ → ℝ) :
    charge k c q (fun t => q t^k) = fun t => penalty k c*q t^(k+1) := by
  ext t
  rw [charge,penalty,pow_succ]
  field_simp
  ring

lemma model_diag (k : ℕ) (c : ℝ) (q : ℝ → ℝ) :
    model k c q (fun t => q t^k) = cost k c q := by
  rw [model,law_pow,charge_pow,integral_const_mul,cost]
  ring

lemma total_lip_le (m : Coeff) {x y v : ℝ} (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hxy : x ≤ y) : |total m v y-total m v x| ≤ y-x := by
  unfold total
  have h := gamma_cont m v
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 x) (h.intervalIntegrable x y),add_sub_cancel_left,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
  have he := intervalIntegral.integral_mono_on hxy (h.norm.intervalIntegrable (μ:=volume) x y)
    (intervalIntegrable_const (c:=1))
    (fun t ht => (Real.norm_eq_abs _).trans_le (gamma_abs m hv (hx.trans ht.1)))
  simpa using he

lemma total_lip (m : Coeff) {x y v : ℝ} (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |total m v y-total m v x| ≤ |y-x| := by
  rcases le_total x y with h|h
  · exact (total_lip_le m hv hx h).trans (le_abs_self _)
  rw [abs_sub_comm y x,abs_sub_comm (total _ _ _)]
  exact (total_lip_le m hv hy h).trans (le_abs_self _)

namespace Reference
variable (A : Reference k)

def fieldCost (w : ℝ → ℝ) (t : ℝ) := total A.m A.v (levels 1 A.c w t)
def influence (q w : ℝ → ℝ) := fun t => charge k A.c q w t - A.fieldCost w t

lemma total_continuous : Continuous (total A.m A.v) :=
  total_cont (continuous_const (y:=A.m)) (continuous_const (y:=A.v)) (continuous_id (X:=ℝ))

lemma fieldCost_meas (hw : Profile w) : Measurable (A.fieldCost w) :=
  A.total_continuous.measurable.comp
    (hw.lev _ _)

lemma fieldCost_int (hw : Profile w) : Integrable (A.fieldCost w) unit :=
  eval_int (g:=total A.m A.v) (u:=levels 1 A.c w) unit A.total_continuous
    (hw.lev _ _) (hw.levels _ A.hc.le)

lemma influence_int (hq : Profile q) (hw : Profile w) :
    Integrable (A.influence q w) unit :=
  (charge_int k A.c hq hw).sub (A.fieldCost_int hw)

lemma influence_pow (q : ℝ → ℝ) :
    A.influence q (fun t => q t^k) = fun t => A.defect (q t) := by
  ext t
  simp only [influence,charge_pow,fieldCost,levels,defect,wall,penalty,pow_one,neg_sub]

lemma influence_lip (hq : Profile q) (hw : Profile w) (hr : Profile r) :
    diff (A.influence q w) (A.influence q r) ≤ 2*A.c*diff w r := by
  unfold diff
  rw [← integral_const_mul]
  refine integral_mono ((A.influence_int hq hw).sub (A.influence_int hq hr)).abs
    ((hw.mean.sub hr.mean).abs.const_mul _) (fun t => ?_)
  have he := total_lip A.m A.hv.le (hr.levels 1 A.hc.le t).1 (hw.levels 1 A.hc.le t).1
  simp only [levels,pow_one,← mul_sub,abs_mul,abs_of_pos A.hc] at he
  have hf : |A.c*q t*(w t-r t)| ≤ A.c*|w t-r t| := by
    rw [abs_mul,abs_mul,abs_of_pos A.hc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right A.hc.le (hq.abs t)) (abs_nonneg _)
  simp only [influence,charge,fieldCost,levels,pow_one,abs_le] at *
  constructor <;> linarith

end Reference
end
end OddSpin.Heat

