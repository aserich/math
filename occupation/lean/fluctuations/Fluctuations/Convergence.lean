module
public import Fluctuations.Rate
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

open scoped RealInnerProductSpace
variable {μ : Measure Paths}

theorem norm_formula {a : Lp ℝ 2 μ} {f : Paths → ℝ} (ha : ⇑a =ᵐ[μ] f) :
    ‖a‖^2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha] with ω hω
  rw [Real.inner_apply,hω,sq]

theorem sub_formula {a b : Lp ℝ 2 μ} {f g : Paths → ℝ} (ha : ⇑a =ᵐ[μ] f)
    (hb : ⇑b =ᵐ[μ] g) : ‖a-b‖^2 = ∫ ω, (f ω - g ω)^2 ∂μ := by
  apply norm_formula
  filter_upwards [ha,hb,Lp.coeFn_sub a b] with ω hx hy hz
  simp only [hz,Pi.sub_apply,hx,hy]

/-- Summability in L² gives a version of the same limit for both modes of convergence. -/
theorem sum_limit (a : ℕ → Lp ℝ 2 μ) (ha : Summable fun i => ‖a (i+1) - a i‖) :
    ∃ b : Lp ℝ 2 μ, Tendsto a atTop (𝓝 b) ∧
       ∀ᵐ ω ∂μ, Tendsto (fun n => a n ω) atTop (𝓝 (b ω)) := by
  let v (i : ℕ) := a (i+1) - a i
  have ht := Lp.hasSum_coeFn_tsum (f:=v) (tsum_eNorm_ne_top_iff_summable_norm.mpr ha)
  let c := ∑' i, v i
  refine ⟨c+a 0,?_,?_⟩
  · have hh := (ha.of_norm.tendsto_sum_tsum_nat).add_const (a 0)
    simpa only [sum_range_sub, sub_add_cancel,c,v] using hh
  have hd : ∀ᵐ ω ∂μ, ∀ n, v n ω = a (n+1) ω - a n ω :=
    ae_all_iff.mpr fun n => Lp.coeFn_sub (a (n+1)) (a n)
  filter_upwards [ht,hd,Lp.coeFn_add c (a 0)] with ω hw hn hc
  rw [hc,Pi.add_apply]
  have hx := hw.tendsto_sum_nat.add_const (a 0 ω)
  simp_rw [hn] at hx
  simpa only [sum_range_sub (fun n => a n ω),sub_add_cancel] using hx

theorem bound_series (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    (a : ℕ → Lp ℝ 2 μ) (ha : ∀ i, ‖a (i+1) - a i‖^2 =
       norm2 d (r+s) h (i+1) - norm2 d (r+s) h i) :
    Summable fun i => ‖a (i+1) - a i‖ := by
  obtain ⟨hz,hz'⟩ := speed_mem P.hd2 (P.lt_k sub)
  have ht := (summable_geometric_of_lt_one hz.le hz').mul_left (√(envelope d (r+s) h))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ht
  intro L
  have hc := (exp_pos _).le.trans (ceiling P sub h L)
  apply le_of_sq_le_sq _ (by positivity)
  rw [ha,mul_pow,Real.sq_sqrt hc]
  exact gain_le P sub h L

end
end Occupy.Product
