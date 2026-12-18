module
public import OnePool.RawIncrement

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Increment
open Sockets Selection
variable {S Q Y : Type} [Fintype S] [Nonempty S] [Fintype Q] [DecidableEq Y]
    {n k N : ℕ} [NeZero n] [NeZero N] {M : Model S Q k} {tag : Fin k → Y}
    {b C t δ ε η h c : ℝ} {I : Finset (Fin n)} {A : Sheet Q k n}

omit [NeZero n] [NeZero N] in
/-- The ceiling on the number of pins is chosen before the vacancy
fraction. This is the uniformity needed for the unscaled sum. -/
theorem steps (r : Ready M tag b) (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ {η c : ℝ}, 0 < η →
    (∀ t ∈ Set.Icc (1-η) 1, ∀ μ, Aligned tag μ → insertion M t μ ≤ c) →
    ∀ δ : ℝ, 0 < δ → ∀ h : ℝ, 0 < h →
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) → (N:ℝ) ≤ α*n →
      GrowthStep M tag n N δ η (c+ε) := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨α,hα,h1,hl⟩ := loss_budget k (Fintype.card S) b (le_refl 0) he'
  refine ⟨α,hα,h1,fun {η c} hη hw δ hδ h hh => ?_⟩
  filter_upwards [comparisons r hδ hh he',hl] with n hr hs _ N _ hN hN' I hi hz hz'
  have hD : 0 < Iᶜ.card := Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hδ (cast_pos n)).trans_le hz)
  obtain ⟨D⟩ := buffers_exist hi hD
  have ht := level_mem I
  have hx : 1-η ≤ ((grown I).card:ℝ)/(n+1:ℝ) := by
    have H : 1-((grown I).card:ℝ)/(n+1:ℝ) ≤ η := by
      rw [level,div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hb := at_population r (D.base_free Q) N ht (hw _ ⟨hx,ht.2⟩)
  have hc := (abs_le.mp (hr N hN I D hz)).2
  linarith only [hb,hc,hs N hN']

omit [NeZero n] [NeZero N] in
/-- Upper bound by any number which majorizes the insertion payoffs
in the limit at full occupancy. The same reserve and the same pin count
work at every intermediate size. -/
theorem sum (r : Ready M tag b) (he : 0 < ε)
    (major : ∀ a : ℝ, 0 < a → ∃ η ∈ Set.Ioc (0:ℝ) 1,
      ∀ t ∈ Set.Icc (1-η) 1, ∀ μ, Aligned tag μ → insertion M t μ ≤ c+a) :
    ∀ᶠ n : ℕ in atTop, Sockets.density M tag n ≤ c+ε := by
  have hq : 0 < ε/4 := by positivity
  have hb := r.nn
  have hu : 0 ≤ 8*roof k b + |c| := by positivity
  obtain ⟨θ,hθ,ht,ht'⟩ := thin (show 0 < ε/2 by positivity) hu
  obtain ⟨α,hα,hα',hv⟩ := steps r hq
  let h := α*θ/2
  have hh : 0 < h := by unfold h;positivity
  obtain ⟨η,hη,hw⟩ := major (ε/4) hq
  let δ := η*θ/4
  have hδ : 0 < δ := by have := hη.1;unfold δ;positivity
  filter_upwards [eventually_positive,window_sizes k hθ ht hη,ceiling_bounds hh,
    limit_subsample hθ (hv hη.1 hw δ hδ h hh)] with L _ hs hN hs'
  obtain ⟨m,D,hm,hmk,hmL,hml,hmr,hdl,hdr⟩ := hs
  obtain ⟨N,hN,hnl,hnr⟩ := hN
  have hn : (N:ℝ) ≤ α*m := by
    unfold h at hnr
    linarith [mul_le_mul_of_nonneg_left hml hα.le]
  have hNm : N ≤ m := Nat.cast_le.mp (hn.trans (mul_le_of_le_one_left (by positivity) hα'))
  have hy : ∀ n : ℕ, ∀ [NeZero n], m ≤ n → n < L →
      GrowthStep M tag n N δ η (c+ε/4+ε/4) := by
    intro n _ hn' hnL
    have hr : (m:ℝ) ≤ n := Nat.cast_le.mpr hn'
    exact hs' n (hml.trans hr) N
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnL.le) hh.le).trans hnl)
      (hn.trans (mul_le_mul_of_nonneg_left hr hα.le))
  have hz := r.telescoping hmk hmL hNm hδ.le hη.1.le hdl hdr hy
  rw [Sockets.density,div_le_iff₀ (cast_pos L)]
  refine hz.trans ?_
  have hcost : (m:ℝ)*(8*roof k b + |c|) ≤ ε/2*L :=
    (mul_le_mul_of_nonneg_right hmr hu).trans (by
      linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) L)])
  have hDm : (D:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  linarith [mul_le_mul_of_nonneg_right hDm hb,
    mul_le_mul_of_nonneg_left (neg_le_abs c) (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) he.le]

end Increment
end Codes.Density
