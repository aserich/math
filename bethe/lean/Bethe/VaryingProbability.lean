module
public import Bethe.Recovery

@[expose] public section
namespace Bethe.Sampled
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- Convergence in probability on a varying family of probability spaces.
Outer probability suffices for the diagonal argument. -/
def InProb (μ : ∀ n, Measure (Ω n)) (x : ∀ n, Ω n → ℝ) (b : ℝ) :=
  ∀ ε > (0:ℝ), Tendsto (fun n => (μ n).real {ω | ε ≤ |x n ω-b|}) atTop (𝓝 0)

/-- A limit holding on every deterministic sequence passing countably
many tests holds in probability whenever each test does. -/
theorem diagonal {I : Type} [Countable I] [Nonempty I] {F : I → ∀ n, Ω n → ℝ}
    {a : I → ℝ} {x : ∀ n, Ω n → ℝ} {b : ℝ}
    (h : ∀ i, InProb μ (F i) (a i))
    (hs : ∀ g : ℕ → ℕ, Tendsto g atTop atTop → ∀ ω : ∀ k, Ω (g k),
      (∀ i, Tendsto (fun k => F i (g k) (ω k)) atTop (𝓝 (a i))) →
        Tendsto (fun k => x (g k) (ω k)) atTop (𝓝 b)) :
    InProb μ x b := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h' => Eventually.of_forall fun _ =>
    h'.trans_le measureReal_nonneg,?_⟩
  intro δ hδ
  by_contra hn
  obtain ⟨u,hu⟩ := exists_surjective_nat I
  let s (k : ℕ) := (range (k+1)).image u
  let B (k n : ℕ) (i : I) := {ω | bias k ≤ |F i n ω - a i|}
  have hx (k : ℕ) : ∃ n ≥ k, ∃ ω : Ω n, ε ≤ |x n ω - b| ∧
      ∀ i ∈ s k, |F i n ω - a i| < bias k := by
    have hh := tendsto_finsetSum (s k) (fun i _ => h i _ (bias_pos k))
    rw [sum_const_zero] at hh
    obtain ⟨n,he,hk,hl⟩ := ((not_eventually.mp hn).and_eventually
      ((eventually_ge_atTop k).and (hh.eventually (gt_mem_nhds hδ)))).exists
    refine ⟨n,hk,?_⟩
    by_contra hy
    refine he (lt_of_le_of_lt ?_ hl)
    refine le_trans (measureReal_mono ?_ (measure_ne_top (μ n) _)) (measureReal_biUnion_finset_le (s k) (B k n))
    intro ω hω
    by_contra hm
    exact hy ⟨ω,hω,fun i hi => lt_of_not_ge fun h' =>
      hm (Set.mem_iUnion₂.mpr ⟨i,hi,h'⟩)⟩
  choose g hg ω hw ht using hx
  have hh := hs g (tendsto_atTop_mono hg tendsto_id) ω fun i => by
    obtain ⟨j,rfl⟩ := hu i
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [eventually_ge_atTop j,bias_lim.eventually (gt_mem_nhds hδ)] with k hk hb
    rw [Real.dist_eq]
    exact (ht k _ (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩)).trans hb
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
  rw [Real.dist_eq] at hk
  exact (hw k).not_gt hk

def InL1 (μ : ∀ n, Measure (Ω n)) (x : ∀ n, Ω n → ℝ) (b : ℝ) :=
  (∀ n, Integrable (x n) (μ n)) ∧
    Tendsto (fun n => ∫ ω, |x n ω - b| ∂μ n) atTop (𝓝 0)

theorem InProb.bounded {x : ∀ n, Ω n → ℝ} {a L : ℝ}
    (h : InProb μ x a) (hm : ∀ n, Measurable (x n)) (hb : ∀ n ω, |x n ω| ≤ L) :
    InL1 μ x a := by
  have hi (n : ℕ) : Integrable (x n) (μ n) := int_bound (hm n) (hb n)
  refine ⟨hi,tendsto_order.mpr ⟨fun _ h' => Eventually.of_forall fun _ =>
    h'.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩⟩
  intro ε hε
  let K := L + |a|
  let s (n : ℕ) := {ω | ε/2 ≤ |x n ω - a|}
  have hu := (h _ (half_pos hε)).const_mul K
  rw [mul_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hs : MeasurableSet (s n) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((hm n).sub_const a))
  have hg (ω : Ω n) : |x n ω - a| ≤ ε/2 + (s n).indicator (fun _ => K) ω := by
    by_cases hw : ω ∈ s n
    · rw [Set.indicator_of_mem hw]
      exact (abs_sub _ _).trans ((add_le_add (hb n ω) le_rfl).trans
        (le_add_of_nonneg_left (half_pos hε).le))
    rw [Set.indicator_of_notMem hw,add_zero]
    exact (lt_of_not_ge hw).le
  have hv := integral_mono ((hi n).sub (integrable_const a)).abs
    ((integrable_const _).add ((integrable_const K).indicator hs)) hg
  simp only [Pi.add_apply,Pi.sub_apply] at hv
  rw [integral_add (integrable_const (ε/2)) ((integrable_const K).indicator hs),
    integral_const,probReal_univ,one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul] at hv
  change K * (μ n).real (s n) < ε / 2 at hn
  exact hv.trans_lt (by linarith)

end
end Bethe.Sampled
