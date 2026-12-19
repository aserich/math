module

public import OddSpin.SignGap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Filter Topology
namespace OddSpin.Twist

noncomputable section

/-!
A quantitative comparison of the two objectives after integrating over
the independent environments at the edge and at the star.
-/

theorem small_power {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, K * a ^ q < c := by
  have ht := ((Real.continuous_rpow_const hq.le).tendsto (0:ℝ)).const_mul K
  rw [Real.zero_rpow hq.ne', mul_zero] at ht
  exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)

/-- The two smallness conditions for the site and edge can be met
    simultaneously throughout a punctured open interval. -/
theorem threshold {p : ℕ} (hp : 0 < p) {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (b K : ℝ) : ∃ a₀ > (0:ℝ), ∀ a ∈ Set.Ioo (0:ℝ) a₀,
    a ≤ 1/8 ∧ 2*K * a ^ ((2:ℝ)/p) ≤ k ∧
    32*b^2*((p:ℝ)-1)*a^((8:ℝ)/p) < δ*(k^2/128) := by
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1/8 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds
  have h₁ := small_power (by positivity : 0 < (2:ℝ)/p) hk (2*K)
  have h₂ := small_power (by positivity : 0 < (8:ℝ)/p)
    (by positivity : 0 < δ*(k^2/128)) (32*b^2*((p:ℝ)-1))
  obtain ⟨a₀,h₀,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.and (h₁.and h₂))
  exact ⟨a₀,h₀,fun a ha => ⟨(he ha).1,(he ha).2.1.le,(he ha).2.2⟩⟩

/-- All four numbers here are the relative power integrals, after
    averaging over the other sign groups, not their logarithms. -/
structure SiteData (p : ℕ) (a k K g : ℝ) : Prop where
  good : ∃ A B C D main tail : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ A+B+C+D ≤ 16 ∧
    cross A B C D = main+tail ∧ k * a ^ ((6:ℝ)-4/p) ≤ |main| ∧
    |tail| ≤ K * a ^ ((6:ℝ)-2/p) ∧ fourGap A B C D ≤ g

theorem SiteData.lower {p : ℕ} (hp : 0 < p) {a k K g : ℝ}
    (h : SiteData p a k K g) (ha : 0 < a) (hk : 0 ≤ k)
    (hs : 2*K * a ^ ((2:ℝ)/p) ≤ k) :
    k^2 / 128 * a ^ ((12:ℝ)-8/p) ≤ g := by
  obtain ⟨A,B,C,D,u,v,hA,hB,hC,hD,hU,he,hu,hv,hg⟩ := h.good
  exact (site_lower hp ha hA hB hC hD hU hk
    (by rw [he]; exact first_dominates hp ha hs hu hv)).trans hg

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem good_integral {f : Ω → ℝ} (hi : Integrable f μ)
    (hf : ∀ x, 0 ≤ f x) {U : Set Ω} (hU : MeasurableSet U)
    {δ L : ℝ} (hδ : δ ≤ μ.real U) (hL : 0 ≤ L)
    (hu : ∀ x ∈ U, L ≤ f x) :
    δ*L ≤ ∫ x, f x ∂μ := by
  apply (mul_le_mul_of_nonneg_right hδ hL).trans
  rw [← smul_eq_mul, ← integral_indicator_const L hU]
  apply integral_mono ((integrable_const L).indicator hU) hi
  intro x
  by_cases hx : x ∈ U
  · simpa [hx] using hu x hx
  · simpa [hx] using hf x

/-- A comparison on arbitrary probability spaces, with different
    randomness allowed at the site and at the edge. -/
theorem integrated_separation {p : ℕ} (hp : 1 ≤ p) {a b k K δ m S S' H H' : ℝ}
    {I D : Ξ → ℝ} {g : Ω → ℝ} {U : Set Ω}
    (hU : MeasurableSet U) (hδ : δ ≤ μ.real U) (hk : 0 ≤ k)
    (hm : 1/2 ≤ m) (ha : 0 < a) (ha' : a ≤ 1/8)
    (hsmall : 2*K*a^((2:ℝ)/p) ≤ k)
    (hsmall' : 32*b^2*((p:ℝ)-1)*a^((8:ℝ)/p) < δ*(k^2/128))
    (hsite : S-S' = ∫ x, g x ∂μ) (hgi : Integrable g μ)
    (hgn : ∀ x, 0 ≤ g x) (hdata : ∀ x ∈ U, SiteData p a k K (g x))
    (hedge : H'-H = ∫ y, edgeGap m (I y) (D y) ∂ν)
    (hI : ∀ y, 1/2 ≤ I y) (hD : ∀ y, |D y| ≤ 2*a^7) :
    S' + (b^2/a^2)*((p:ℝ)-1)*H' < S + (b^2/a^2)*((p:ℝ)-1)*H := by
  apply separate hp ha _ _ hsmall'
  · rw [hedge]
    have hb (y : Ξ) := edge_bound hm (hI y) ha ha' (hD y)
    have hu := integral_mono_of_nonneg (μ := ν)
      (Eventually.of_forall (fun y => (hb y).1)) (integrable_const (32*a^14))
      (Eventually.of_forall fun y => (hb y).2)
    simpa using hu
  · rw [hsite, mul_assoc]
    exact good_integral hgi hgn hU hδ (by positivity)
      (fun x hx => (hdata x hx).lower hp ha hk hsmall)

end
end OddSpin.Twist
