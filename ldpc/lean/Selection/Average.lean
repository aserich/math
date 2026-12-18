module
public import Selection.Finite
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

section change
variable {X A : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace A]

theorem uniform_eval {f : A → X → ℝ} (hf : Continuous (Function.uncurry f))
    (a : A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 a, ∀ x : X, |f y x - f a x| ≤ ε := by
  let g : C(A × X,ℝ) := ⟨_,hf⟩
  have hc : Continuous g.curry := g.curry.continuous
  filter_upwards [hc.continuousAt.eventually (Metric.ball_mem_nhds (g.curry a) he)]
    with y hy x
  rw [dist_eq_norm] at hy
  exact (Real.norm_eq_abs _).symm.trans_le
    (((g.curry y - g.curry a).norm_coe_le_norm x).trans hy.le)

theorem continuous_param {E : A → (X → ℝ) → ℝ}
    (hc : ∀ f, Continuous f → Continuous fun a => E a f)
    (hu : ∀ a f g, Continuous f → Continuous g → ∀ ε : ℝ, (∀ i, |f i - g i| ≤ ε) →
      |E a f - E a g| ≤ ε)
    {f : A → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun a => E a (f a) := by
  have hs (a : A) : Continuous (f a) := hf.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.mpr fun a => Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := half_pos he
  filter_upwards [uniform_eval hf a hp,
    (hc (f a) (hs a)).continuousAt.eventually (Metric.ball_mem_nhds (E a (f a)) hp)]
    with y hy h
  rw [Real.dist_eq] at h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_sub_le _ (E y (f a)) _)
    ((add_lt_add_of_le_of_lt (hu y _ _ (hs y) (hs a) _ hy) h).trans_eq (add_halves _))
end change

section
variable {Q : Type} [Fintype Q] {μ ν : Trial Q} {f g : Dist Q → ℝ}

theorem av_int (μ : Trial Q) (hf : Continuous f) :
    Integrable f (μ : Measure (Dist Q)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem av_ext (h : ∀ f : Dist Q → ℝ, Continuous f → av μ f = av ν f) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => h f f.continuous)

theorem av_sub (μ : Trial Q) (hf : Continuous f) (hg : Continuous g) :
    av μ (fun x => f x - g x) = av μ f - av μ g :=
  integral_sub (av_int μ hf) (av_int μ hg)

theorem av_add (μ : Trial Q) (hf : Continuous f) (hg : Continuous g) :
    av μ (fun x => f x + g x) = av μ f + av μ g :=
  integral_add (av_int μ hf) (av_int μ hg)

theorem av_left (μ : Trial Q) (c : ℝ) (f : Dist Q → ℝ) :
    av μ (fun x => c * f x) = c * av μ f := integral_const_mul c _

theorem av_right (μ : Trial Q) (c : ℝ) (f : Dist Q → ℝ) :
    av μ (fun x => f x * c) = av μ f * c := integral_mul_const c _

@[simp] theorem av_const (μ : Trial Q) (c : ℝ) :
    av μ (fun _ => c) = c := by simp [av]

theorem av_mono (μ : Trial Q) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : av μ f ≤ av μ g :=
  integral_mono (av_int μ hf) (av_int μ hg) h

theorem av_sum {I : Type*} (s : Finset I) {f : Dist Q → I → ℝ}
    (h : ∀ i ∈ s, Continuous fun x => f x i) :
    av μ (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, av μ (fun x => f x i) :=
  integral_finsetSum s (fun i hi => av_int μ (h i hi))

theorem av_dist (μ : Trial Q) (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (h : ∀ i, |f i - g i| ≤ ε) : |av μ f - av μ g| ≤ ε := by
  rw [← av_sub μ hf hg]
  apply abs_le.mpr
  exact ⟨(av_const μ (-ε)).symm.trans_le
    (av_mono μ continuous_const (hf.sub hg) fun x => (abs_le.mp (h x)).1),
    (av_mono μ (hf.sub hg) continuous_const fun x =>
      (abs_le.mp (h x)).2).trans_eq (av_const μ ε)⟩

theorem av_ct (hf : Continuous f) : Continuous fun μ : Trial Q => av μ f :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

theorem av_vary {A : Type} [TopologicalSpace A] {f : A → Dist Q → ℝ}
    {ν : A → Trial Q} (hν : Continuous ν) (hf : Continuous (Function.uncurry f)) :
    Continuous fun a => av (ν a) (f a) :=
  continuous_param (E := fun a => av (ν a)) (fun _ h => (av_ct h).comp hν)
    (fun a _ _ h h' _ => av_dist (ν a) h h') hf

theorem av_swap {X : Type} [Fintype X] (μ : Trial Q) (ν : Trial X)
    {t : Dist Q → Dist X → ℝ} (ht : Continuous (Function.uncurry t)) :
    av μ (fun i => av ν (t i)) = av ν (fun j => av μ (fun i => t i j)) :=
  integral_integral_swap (f := t)
    (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
end

end
end Selection

