module
public import Bethe.GWMaximum

@[expose] public section
namespace Bethe.GW.Growth
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {k : A → ℕ} (hk : Measurable k) {p x y : ℝ}

def chance (p x : ℝ) (n : ℕ) := 1 - (1-p*x)^n
def rate (p x : ℝ) (n : ℕ) := p * ∑ i ∈ range n, (1-p*x)^i

def next (k : A → ℕ) (p x : ℝ) := ∫ a, chance p x (k a) ∂μ
def mean (k : A → ℕ) (p : ℝ) := ∫⁻ a, ENNReal.ofReal (p * k a) ∂μ

theorem times_rate (p x : ℝ) (n : ℕ) : x * rate p x n = chance p x n := by
  rw [rate,chance,← mul_neg_geom_sum]
  ring

theorem miss (hp : UnitProb p) (hx : UnitProb x) : UnitProb (1-p*x) :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hx.1 hp.2).trans hx.2),
    sub_le_self _ (mul_nonneg hp.1 hx.1)⟩

theorem bounded (hp : UnitProb p) (hx : UnitProb x) (n : ℕ) :
    UnitProb (chance p x n) :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (miss hp hx).1 (miss hp hx).2),
    sub_le_self _ (pow_nonneg (miss hp hx).1 _)⟩

theorem rate_nn (hp : UnitProb p) (hx : UnitProb x) (n : ℕ) :
    0 ≤ rate p x n :=
  mul_nonneg hp.1 (sum_nonneg fun _ _ => pow_nonneg (miss hp hx).1 _)

theorem rate_cap (hp : UnitProb p) (hx : UnitProb x) (n : ℕ) :
    rate p x n ≤ (1-p*x)*(p*n) + p*(p*x) := by
  have he : (∑ i ∈ range n, (1-p*x)^i) ≤ (1-p*x)*n + p*x := by
    cases n with
    | zero => simp [mul_nonneg hp.1 hx.1]
    | succ m =>
      rw [sum_range_succ',pow_zero]
      have h := sum_le_sum (s:=range m) fun i _ =>
        show (1-p*x)^(i+1) ≤ 1-p*x from by
          rw [pow_succ]
          exact mul_le_of_le_one_left (miss hp hx).1 (pow_le_one₀ (miss hp hx).1 (miss hp hx).2)
      rw [sum_const,card_range,nsmul_eq_mul] at h
      push_cast
      linarith
  exact (mul_le_mul_of_nonneg_left he hp.1).trans_eq (by ring)

theorem rate_limit (p : ℝ) (n : ℕ) :
    Tendsto (fun j => rate p (Tree.bias j) n) atTop (𝓝 (p*n)) := by
  have he : Continuous (fun x => rate p x n) := by unfold rate; fun_prop
  have hh : rate p 0 n = p*n := by simp [rate]
  exact hh ▸ (he.tendsto 0).comp Tree.bias_lim

include hk

theorem chance_int (hp : UnitProb p) (hx : UnitProb x) :
    Integrable (fun a => chance p x (k a)) μ :=
  int_bound (meas_discrete (chance p x) hk) fun _ =>
    (abs_of_nonneg (bounded hp hx _).1).trans_le (bounded hp hx _).2

theorem monotone (hp : UnitProb p) (hx : UnitProb x) (hy : UnitProb y) (h : x ≤ y) :
    next μ k p x ≤ next μ k p y := by
  apply integral_mono (chance_int μ hk hp hx) (chance_int μ hk hp hy)
  exact fun _ => sub_le_sub_left (pow_le_pow_left₀ (miss hp hy).1
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h hp.1) _) _) _

theorem continuous_at (hp : UnitProb p) {f : ℕ → ℝ} (hf : ∀ i, UnitProb (f i))
    (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun i => next μ k p (f i)) atTop (𝓝 (next μ k p x)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun i => (meas_discrete (chance p (f i)) hk).aestronglyMeasurable)
    (integrable_const 1)
  · intro i
    exact Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]
      exact (abs_of_nonneg (bounded hp (hf i) (k a)).1).trans_le (bounded hp (hf i) (k a)).2
  exact Eventually.of_forall fun a =>
    (show Continuous (fun t => chance p t (k a)) by unfold chance;fun_prop).continuousAt.tendsto.comp h

theorem ratio (hp : UnitProb p) (hx : UnitProb x) (h₀ : 0 < x) :
    (∫⁻ a, ENNReal.ofReal (rate p x (k a)) ∂μ) = ENNReal.ofReal (next μ k p x / x) := by
  have he (n : ℕ) : chance p x n / x = rate p x n := by
    rw [← times_rate];field_simp
  rw [next,← integral_div,ofReal_integral_eq_lintegral_ofReal ((chance_int μ hk hp hx).div_const _)
    (Eventually.of_forall fun a => div_nonneg (bounded hp hx _).1 h₀.le)]
  simp_rw [he]

end
end Bethe.GW.Growth
