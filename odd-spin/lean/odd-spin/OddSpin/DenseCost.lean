module

public import OddSpin.Layers

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica

/-! # The diagonal Gaussian objective
Variance levels are distributed according to the quantile of the first
coordinate. We work up to changes on null sets at the breakpoints. -/

variable {y z : ℝ → ℝ} {k : ℕ} {q v c : ℝ}

def levels (k : ℕ) (c : ℝ) (y : ℝ → ℝ) (u : ℝ) := c*y u^k
def law (k : ℕ) (c : ℝ) (y : ℝ → ℝ) := cdfOf unit (levels k c y)
def penalty (k : ℕ) (c : ℝ) := (k:ℝ)/(k+1)*c
def cost (k : ℕ) (c : ℝ) (y : ℝ → ℝ) :=
  site c (law k c y) - c/2 + (penalty k c/2) * ∫ t, y t^(k+1) ∂unit

def diff (y z : ℝ → ℝ) := ∫ t, |y t-z t| ∂unit

lemma Profile.lev (h : Profile y) (k : ℕ) (c : ℝ) : Measurable (levels k c y) :=
  measurable_const.mul (h.meas.pow_const _)

lemma Profile.powers (h : Profile y) (k : ℕ) : Profile (fun t => y t^k) :=
  ⟨h.meas.pow_const _, fun t =>
    ⟨pow_nonneg (h.range t).1 _,pow_le_one₀ (h.range t).1 (h.range t).2⟩⟩

lemma Profile.levels (h : Profile y) (k : ℕ) (hc : 0 ≤ c) (t : ℝ) :
    Heat.levels k c y t ∈ Icc (0:ℝ) c :=
  ⟨mul_nonneg hc ((h.powers k).range t).1,
    mul_le_of_le_one_right hc ((h.powers k).range t).2⟩

lemma Profile.law (h : Profile y) (k : ℕ) (c : ℝ) : CDF (Heat.law k c y) :=
  cdf unit (h.lev k c)

lemma Profile.mean (h : Profile y) : Integrable y unit := bounded h.meas h.abs

lemma diff_nonneg (y z : ℝ → ℝ) : 0 ≤ diff y z := integral_nonneg fun _ => abs_nonneg _

lemma diff_triangle (h : Profile y) (g : Profile z) {x : ℝ → ℝ} (i : Profile x) :
    diff y x ≤ diff y z + diff z x := by
  unfold diff
  have he := integral_add (h.mean.sub g.mean).abs (g.mean.sub i.mean).abs
  simp only [Pi.sub_apply] at he
  rw [← he]
  exact integral_mono (h.mean.sub i.mean).abs
    ((h.mean.sub g.mean).abs.add (g.mean.sub i.mean).abs) fun _ => abs_sub_le _ _ _

lemma diff_power (h : Profile y) (g : Profile z) (k : ℕ) :
    diff (fun t => y t^k) (fun t => z t^k) ≤ k*diff y z := by
  unfold diff
  rw [← integral_const_mul]
  exact integral_mono ((h.powers k).mean.sub (g.powers k).mean).abs
    ((h.mean.sub g.mean).abs.const_mul _) fun t => pow_lip (h.abs t) (g.abs t) _

lemma law_bound (k : ℕ) (hc : 0 ≤ c) (h : Profile y) (g : Profile z) :
    dist₁ 0 c (law k c y) (law k c z) ≤ c*(k*diff y z) := by
  refine (cdf_dist unit hc (h.lev k c) (g.lev k c) (h.levels k hc) (g.levels k hc)).trans ?_
  simp_rw [levels,← mul_sub,abs_mul,abs_of_nonneg hc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (diff_power h g k) hc

lemma cost_bound (k : ℕ) (hc : 0 ≤ c) (h : Profile y) (g : Profile z) :
    |cost k c y-cost k c z| ≤ (c*k/2+|penalty k c/2| *(k+1))*diff y z := by
  have ht := (site_lip (h.law k c) (g.law k c) hc).trans
    (div_le_div_of_nonneg_right (law_bound k hc h g) (by norm_num : 0 ≤ (2:ℝ)))
  have hu : |(∫ t, y t^(k+1) ∂unit) - (∫ t, z t^(k+1) ∂unit)| ≤
      (k+1:ℝ)*diff y z := by
    rw [← integral_sub (h.powers _).mean (g.powers _).mean]
    exact abs_integral_le_integral_abs.trans (by simpa [diff] using diff_power h g (k+1))
  have hu' := mul_le_mul_of_nonneg_left hu (abs_nonneg (penalty k c/2))
  rw [← abs_mul] at hu'
  unfold cost
  rw [abs_le] at *
  constructor <;> linarith

lemma plateau_profile (m : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : CDF (plateau m q) := by
  have h : Monotone (plateau m q) := by
    intro x y h
    simp only [plateau]
    split <;> split <;> first | exact le_rfl | exact hq.1 | linarith
  exact ⟨⟨h.measurable,fun t => by unfold plateau; split <;> simp [hq]⟩,h⟩

lemma plateau_integral (m : Coeff) (q : ℝ) (f : ℝ → ℝ) :
    (∫ t, f (plateau m.val q t) ∂unit) = m.val*f 0 + (1-m.val)*f q := by
  have hi (x y : ℝ) : IntervalIntegrable (fun t => f (plateau m.val q t)) volume x y := by
    simp only [plateau,apply_ite f]
    have hm : Measurable (fun t => if m.val < t then f q else f 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
    constructor <;> apply bounded hm (C:=max |f q| |f 0|) <;> intro t <;>
      split <;> first | exact le_max_left _ _ | exact le_max_right _ _
  rw [unit,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 m.val) (hi m.val 1),
    io_const m.property.1 (c:=f 0) (fun t ht => by simp [plateau,not_lt.mpr ht.2]),
    io_const m.property.2 (c:=f q) (fun t ht => by simp [plateau,ht.1]),sub_zero]

lemma plateau_law (m : Coeff) (hk : 0 < k) (c q : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    law k c (plateau m.val q) t = reference m (c*q^k) t := by
  rw [law,cdfOf,show (fun z => flag (levels k c (plateau m.val q) z) t) =
    (fun z => (fun x => flag (c*x^k) t) (plateau m.val q z)) by rfl,plateau_integral m q (fun x => flag (c*x^k) t)]
  simp only [flag,zero_pow hk.ne',mul_zero,ite_eq_left ht,mul_one,reference]
  split <;> split <;> first | ring1 | linarith

def stepCost (k : ℕ) (c : ℝ) (m : Coeff) (q : ℝ) :=
  site c (reference m (c*q^k)) - c/2 + (penalty k c/2)*((1-m.val)*q^(k+1))

lemma plateau_cost (m : Coeff) (hk : 0 < k) (hc : 0 ≤ c) (hq : q ∈ Icc (0:ℝ) 1) :
    cost k c (plateau m.val q) = stepCost k c m q := by
  unfold cost stepCost
  rw [site_congr hc ((plateau_profile _ hq).law k c) (CDF.reference m _)
    (fun t ht => plateau_law m hk c q t ht.1.le),plateau_integral m q (fun x => x^(k+1))]
  simp

end
end OddSpin.Heat

