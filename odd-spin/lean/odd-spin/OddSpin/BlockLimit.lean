module

public import OddSpin.GaussianCriterion

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.OneStep
noncomputable section

/-!
# The one-block and two-block tests

The law of the root may change with a. The paired moment uses independent
draws *given the same root*. Together with the one-block moment this gives
L² convergence of the conditional moment, for every j.
-/

theorem Z_cont_m {m : ℝ} (hm : m < 1) (v : ℝ) :
    ContinuousAt (fun n => Z n v) m := by
  apply continuousAt_of_dominated _ _ (cosh_int v)
  · exact Eventually.of_forall fun x =>
      (Real.continuous_const_rpow (Real.cosh_pos x).ne').continuousAt
  · exact Eventually.of_forall fun n => (tiltWeight_cont n).aestronglyMeasurable
  · filter_upwards [eventually_le_nhds hm] with n hn
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (tiltWeight_pos _ _)]
    simpa [tiltWeight] using Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) hn

theorem gaussianMoment_cont {m v : ℝ} (hm : m < 1) (hv : 0 < v) (j : ℕ) :
    ContinuousAt (fun n => gaussianMoment n v j) m := by
  unfold gaussianMoment
  refine ContinuousAt.div ?_ (Z_cont_m hm v) (Z_pos hm.le hv).ne'
  apply continuousAt_of_dominated _ _ (cosh_int v)
  · filter_upwards with x
    exact (Real.continuous_const_rpow (Real.cosh_pos x).ne').continuousAt.mul
      continuousAt_const
  · filter_upwards [eventually_le_nhds hm] with n hn
    exact (moment_int hn v _).aestronglyMeasurable
  · filter_upwards [eventually_le_nhds hm] with n hn
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (tiltWeight_pos _ _),abs_pow]
    refine (mul_le_of_le_one_right (tiltWeight_pos _ _).le
      (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le)).trans ?_
    simpa [tiltWeight] using Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) hn

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

def block (X : Base Ω S) (j k : ℕ) :=
  ∫ w, (mom X j w)^k ∂X.outer

lemma block_int (X : Base Ω S) (j k : ℕ) :
    Integrable (fun w => (mom X j w)^k) X.outer := by
  refine int_bdd (by fun_prop) (C := 1) fun w => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (mom_bound X j w)

lemma root_error (X : Base Ω S) (l : ℕ → ℝ) (j : ℕ) :
    error X l j = block X j 2 - 2 * l j * block X j 1 + (l j)^2 := by
  have h := (block_int X j 1).const_mul (2*l j)
  have g := block_int X j 2
  unfold error block
  simp_rw [show ∀ z : ℝ, (z-l j)^2 = z^2-2*l j*z^1+(l j)^2 from fun z => by ring]
  rw [integral_add (f := fun w => mom X j w ^ 2 - 2*l j*mom X j w ^ 1) (g.sub h) (integrable_const _),integral_sub g h,
    integral_const_mul,integral_const]
  simp

variable {m₀ v : ℝ} {m : ℝ → ℝ} {X : ℝ → Base Ω S}

def BlockEstimates (X : ℝ → Base Ω S) (m : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ j, 1 ≤ j → ∀ k ∈ Set.Icc (1:ℕ) 2,
    Tendsto (fun a => block (X a) j k - gaussianMoment (m a) v j ^ k)
      (𝓝[>] (0:ℝ)) (𝓝 0)

theorem BlockEstimates.tendsto (h : BlockEstimates X m v)
    (hm : m₀ < 1) (hv : 0 < v) (ht : Tendsto m (𝓝[>] 0) (𝓝 m₀))
    {j : ℕ} (hj : 1 ≤ j) {k : ℕ} (hk : k ∈ Set.Icc (1:ℕ) 2) :
    Tendsto (fun a => block (X a) j k) (𝓝[>] (0:ℝ)) (𝓝 (gaussianMoment m₀ v j ^ k)) := by
  have hh := (h j hj k hk).add (((gaussianMoment_cont hm hv j).tendsto.comp ht).pow k)
  simpa [Function.comp_def] using hh

theorem BlockEstimates.root_limit (h : BlockEstimates X m v)
    (hm : m₀ < 1) (hv : 0 < v) (ht : Tendsto m (𝓝[>] 0) (𝓝 m₀))
    (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun a => error (X a) (gaussianMoment m₀ v) j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h₁ := h.tendsto hm hv ht hj (show (1:ℕ) ∈ Set.Icc 1 2 by simp)
  have h₂ := h.tendsto hm hv ht hj (show (2:ℕ) ∈ Set.Icc 1 2 by simp)
  have h₃ := (h₂.sub (h₁.const_mul (2 * gaussianMoment m₀ v j))).add_const
    (gaussianMoment m₀ v j ^ 2)
  rw [show ∀ x : ℝ, x^2-2*x*x^1+x^2 = 0 by intro x; ring] at h₃
  simpa only [root_error] using h₃

theorem BlockEstimates.converges (h : BlockEstimates X m v)
    (hm : m₀ ∈ Set.Ioo (0:ℝ) 1) (hv : 0 < v) (ht : Tendsto m (𝓝[>] 0) (𝓝 m₀)) :
    Converges X m m₀ v := ⟨hm,hv,ht,fun j hj => h.root_limit hm.2 hv ht j hj.1⟩

end
end OddSpin.OneStep
