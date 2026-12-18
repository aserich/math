module
public import Bethe.CMVariance
public import Bethe.AtomicLimit

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

open Bethe.Tree

theorem choose_sample {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {I : Type} (s : Finset I) (f : I → X → ℝ) (p : X → ℝ)
    (hi : ∀ i, Integrable (f i) μ) (hn : ∀ i x, 0 ≤ f i x)
    (hp : Integrable p μ) {L ε δ : ℝ} (hL : 0 < L) (hb : ∀ x, p x ≤ L)
    (hε : 0 < ε) (hδ : 0 < δ) (hg : ε ≤ ∫ x, p x ∂μ)
    (hs : L / δ * (∑ i ∈ s, ∫ x, f i x ∂μ) < ε/2) :
    ∃ x, ε/2 ≤ p x ∧ ∀ i ∈ s, f i x ≤ δ := by
  by_contra he
  have hc (x) : p x ≤ ε/2 + L / δ * (∑ i ∈ s, f i x) := by
    have hu := sum_nonneg (s:=s) (fun i _ => hn i x)
    have hm := div_pos hL hδ
    by_cases h : ε/2 ≤ p x
    · have hq : ¬ ∀ i ∈ s, f i x ≤ δ := fun hx => he ⟨x,h,hx⟩
      push Not at hq
      obtain ⟨i,hi',hj⟩ := hq
      have hh := hj.le.trans (single_le_sum (f:=fun i => f i x) (fun j _ => hn j x) hi')
      have hl := mul_le_mul_of_nonneg_left hh hm.le
      rw [div_mul_cancel₀ _ hδ.ne'] at hl
      linarith [hb x]
    exact (le_of_not_ge h).trans (le_add_of_nonneg_right (mul_nonneg hm.le hu))
  have hi' := integrable_finsetSum s (fun i _ => hi i)
  have he' := integral_mono hp ((integrable_const (ε/2)).add (hi'.const_mul (L/δ))) hc
  change (∫ x, p x ∂μ) ≤ ∫ x, ε/2 + L / δ * (∑ i ∈ s, f i x) ∂μ at he'
  rw [integral_add (integrable_const _) (hi'.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_finsetSum s (fun i _ => hi i)] at he'
  linarith

/-- Countably many bounded tests suffice. A failure of convergence in
mean would yield deterministic samples contradicting the pointwise theorem. -/
theorem transfer {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    {I : Type} [Countable I] [Nonempty I] (f : I → ∀ n, X n → ℝ) (p : ∀ n, X n → ℝ)
    (hi : ∀ i n, Integrable (f i n) (μ n)) (hn : ∀ i n x, 0 ≤ f i n x)
    (hf : ∀ i, Tendsto (fun n => ∫ x, f i n x ∂μ n) atTop (𝓝 0))
    (hm : ∀ n, Measurable (p n)) (hp : ∀ n x, 0 ≤ p n x)
    {L : ℝ} (hL : 0 < L) (hb : ∀ᶠ n in atTop, ∀ x, p n x ≤ L)
    (hd : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ x : ∀ k, X (a k),
      (∀ i, Tendsto (fun k => f i (a k) (x k)) atTop (𝓝 0)) →
        Tendsto (fun k => p (a k) (x k)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, p n x ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg (hp n)),?_⟩
  intro ε hε
  by_contra he
  obtain ⟨g,hg⟩ := exists_surjective_nat I
  let s (k : ℕ) := (range (k+1)).image g
  have hs (k : ℕ) : ∃ n ≥ k, ∃ x : X n, ε/2 ≤ p n x ∧ ∀ i ∈ s k, f i n x ≤ bias k := by
    have hl := (tendsto_finsetSum (s k) (fun i _ => hf i)).const_mul (L / bias k)
    rw [sum_const_zero,mul_zero] at hl
    obtain ⟨n,hg',hb',hk,hu⟩ := ((not_eventually.mp he).and_eventually (hb.and
      ((eventually_ge_atTop k).and (hl.eventually (gt_mem_nhds (half_pos hε)))))).exists
    exact ⟨n,hk,choose_sample (s k) (fun i => f i n) (p n) (fun i => hi i n)
      (fun i => hn i n) (int_bound (hm n) fun x =>
        (abs_of_nonneg (hp n x)).trans_le (hb' x)) hL hb' hε (bias_pos k) (le_of_not_gt hg') hu⟩
  choose a ha x hx ht using hs
  have hh := hd a (tendsto_atTop_mono ha tendsto_id) x (fun i => by
    obtain ⟨j,rfl⟩ := hg i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bias_lim
      (Eventually.of_forall fun _ => hn _ _ _) ((eventually_ge_atTop j).mono fun k hk =>
        ht k _ (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩)))
  exact (half_pos hε).not_ge (ge_of_tendsto hh (Eventually.of_forall hx))

end
end Bethe.CM
