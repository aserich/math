module
public import Fluctuations.Convergence

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

open scoped RealInnerProductSpace
variable {μ : Measure Paths} [IsProbabilityMeasure μ]

structure Moments (μ : Measure Paths) (d k h : ℕ) (W : Paths → ℝ) : Prop where
  measurable : Measurable W
  square : MemLp W 2 μ
  paths : ∀ᵐ ω ∂μ, Tendsto (fun L => part d k h L ω) atTop (𝓝 (W ω))
  quadratic : Tendsto (fun L => ∫ ω, (part d k h L ω - W ω)^2 ∂μ) atTop (𝓝 0)
  mean : (∫ ω, W ω ∂μ) = 1
  second : (∫ ω, W ω^2 ∂μ) = envelope d k h

omit [IsProbabilityMeasure μ] in
theorem inner_one {a : Lp ℝ 2 μ} (ha : ∀ᵐ ω ∂μ, a ω = 1) (b : Lp ℝ 2 μ) :
    ⟪b,a⟫ = ∫ ω, b ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha] with ω hw
  rw [Real.inner_apply,hw,mul_one]

theorem limit_product (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (hμ : HasCounts μ d (r+s) h) :
    ∃ W, Moments μ d (r+s) h W := by
  have hp (i : ℕ) : MemLp (part d (r+s) h i) 2 μ :=
    (memLp_two_iff_integrable_sq (mean_part hμ P.hd2 P.hk i).1.1).mpr
      (square_part hμ P.hd2 P.hk i).1
  let a := fun i => (hp i).toLp _
  have ha (i : ℕ) : ⇑(a i) =ᵐ[μ] part d (r+s) h i := (hp i).coeFn_toLp
  obtain ⟨b,hb,hb'⟩ := sum_limit a (bound_series P sub h a fun i =>
    (sub_formula (ha (i+1)) (ha i)).trans (difference hμ P.hd2 P.hk i).2)
  refine ⟨b,(Lp.stronglyMeasurable _).measurable,Lp.memLp _,?_,?_,?_,?_⟩
  · have hj : ∀ᵐ ω ∂μ, ∀ i, a i ω = part d (r+s) h i ω := ae_all_iff.mpr ha
    filter_upwards [hb',hj] with ω hx hy
    exact hx.congr hy
  · have hh := ((hb.sub_const b).norm.pow 2)
    rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    exact hh.congr fun i => sub_formula (ha i) (Filter.EventuallyEq.rfl)
  · have he : ∀ᵐ ω ∂μ, a 0 ω = 1 :=
      (ha 0).mono fun ω hw => hw.trans (part_zero _ _ _ _)
    rw [← inner_one he]
    exact tendsto_nhds_unique_of_eventuallyEq
      (hb.inner (tendsto_const_nhds (x:=a 0))) tendsto_const_nhds
      (Eventually.of_forall fun i => (inner_one he (a i)).trans
        ((integral_congr_ae (ha i)).trans (mean_part hμ P.hd2 P.hk i).2))
  · rw [← norm_formula (a:=b) (EventuallyEq.rfl)]
    exact tendsto_nhds_unique_of_eventuallyEq (hb.norm.pow 2) (square_tendsto P sub h)
      (Eventually.of_forall fun i => (norm_formula (ha i)).trans (square_part hμ P.hd2 P.hk i).2)

end
end Occupy.Product
