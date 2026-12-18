import Tests
import LocalLimits
import GraphLimits
open Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel
noncomputable section
namespace Codes.Coding
variable {Y : Type} [MeasurableSpace Y]
variable {d m k : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    (W : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

theorem moving {A : Type} [TopologicalSpace A] {F : ℕ → A → ℝ} {f : A → ℝ}
    (hu : TendstoUniformly F f atTop) (hc : ∀ i, Continuous (F i))
    {x : ℕ → A} {a : A} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hx : Tendsto x atTop (𝓝 a)) : Tendsto (fun n => F (r n) (x n)) atTop (𝓝 (f a)) := by
  have ht := ((hu.continuous (Eventually.of_forall hc).frequently).tendsto a).comp hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hr.eventually (Metric.tendstoUniformly_iff.mp hu (ε/2) (half_pos he)),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with n hn hm
  exact (dist_triangle _ (f (x n)) _).trans_lt ((add_lt_add
    ((dist_comm _ _).trans_lt (hn (x n))) hm).trans_eq (add_halves ε))

theorem exchange {F : ℕ → ℕ → ℝ} {f g : ℕ → ℝ} {z : ℝ} {r : ℕ → ℕ}
    (hu : TendstoUniformly F f atTop) (ht : ∀ n, Tendsto (F n) atTop (𝓝 (g n)))
    (hr : Tendsto r atTop atTop) (hg : Tendsto (g ∘ r) atTop (𝓝 z)) :
    Tendsto f atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨j,hj,hz⟩ := ((hr.eventually (Metric.tendstoUniformly_iff.mp hu _ he')).and
    (Metric.tendsto_nhds.mp hg _ he')).exists
  filter_upwards [Metric.tendsto_nhds.mp (ht (r j)) _ he'] with n hn
  change dist (g (r j)) z < _ at hz
  linarith [hj n,dist_triangle (f n) (F (r j) n) z,dist_triangle (F (r j) n) (g (r j)) z]

variable [NeZero d] [NeZero k]
theorem bms (hs : ∀ i, Sym (W i)) :
    let P := design v w (exactChannel W)
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y / Real.log 2 ≤ functional P x / Real.log 2) ∧
      Tendsto (fun n => codeEntropy P n / Real.log 2) atTop (𝓝 (functional P x / Real.log 2)) := by
  let P := design v w (exactChannel W)
  let D := fun n => design v w (coarse W n)
  choose x hsym hfix hmax hlim using fun n => code_formula (binary v w W hs n)
  obtain ⟨a,r,hr,hx⟩ := CompactSpace.tendsto_subseq x
  have ht := hr.tendsto_atTop
  have hv := value_uniform v w W
  have hp := moving hv (functional_ct v w W hs) ht hx
  refine ⟨a,?_,?_,?_,(exchange (g:=fun j => functional (D j) (x j))
    (graph_uniform v w W) hlim ht hp).div_const _⟩
  · intro f hf
    apply tendsto_nhds_unique_of_eventuallyEq
      (((av_ct (hf.comp (permute_ct _))).tendsto a).comp hx)
      (((av_ct hf).tendsto a).comp hx)
    exact Eventually.of_forall fun i => hsym (r i) f hf
  · funext i
    apply av_ext
    intro f hf
    have hu := step_test v w W i hf
    have hg := moving hu (fun n => (av_ct hf).comp (step_ct v w W n i)) ht hx
    apply tendsto_nhds_unique_of_eventuallyEq hg (((av_ct hf).tendsto a).comp hx)
    refine Eventually.of_forall fun n => ?_
    change av ((D (r n)).step 1 (common k (x (r n))) i) f = av (x (r n)) f
    rw [show (D (r n)).step 1 (common k (x (r n))) = _ from hfix (r n)]
    rfl
  · intro y
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact le_of_tendsto_of_tendsto' ((hv.tendsto_at y).comp ht) hp (fun n => hmax (r n) y)

theorem gaussian (a : Fin d → ℝ) (σ2 : Fin d → NNReal) :
    let P := design v w (exactChannel (fun i => awgn (a i) (σ2 i)))
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y / Real.log 2 ≤ functional P x / Real.log 2) ∧
      Tendsto (fun n => codeEntropy P n / Real.log 2) atTop (𝓝 (functional P x / Real.log 2)) :=
  bms v w _ (fun i => gaussian_sym (a i) (σ2 i))
end Codes.Coding
