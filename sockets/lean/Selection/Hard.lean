module
public import Selection.Stability

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

theorem SelectionLimit.optimum (h : ∀ z, W z ∈ Set.Icc 0 b) (hb : 1 ≤ b) (ht : 0 ≤ t)
    (hs : SelectionLimit p W t) :
    ∃ c, Optimum p W t 0 c ∧ Tendsto (density p W t) atTop (𝓝 c) := by
  obtain ⟨μ,hm,hmax,htd⟩ := hs
  refine ⟨_,⟨μ,(fixed_iff h hb ht).mp hm,value_zero p W t μ,?_⟩,htd⟩
  intro ν hν
  rw [value_zero]
  exact hmax _ ((fixed_iff h hb ht).mpr hν)

theorem blur_estimate (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    {c : ℝ} (ho : Optimum p W t 0 c) {ε : ℝ} (he : 0 < ε) :
    ∃ s ∈ Set.Ioc (0:ℝ) 1,
      (∀ c', Optimum p (blur s W) t 0 c' → |c' - c| < ε) ∧
      ∀ n : ℕ, 0 < n → |density p (blur s W) t n - density p W t n| ≤ ε := by
  have hp : 0 < t+1 := by positivity
  have hd := soft_uniform b (div_pos he hp)
  obtain ⟨s,hs,hu,hl,hh⟩ := (near01.and ((blur_upper hb h ht ho he).and
    ((blur_lower hb h ht ho he).and (hd.filter_mono nhdsWithin_le_nhds)))).exists
  refine ⟨s,hs,?_,?_⟩
  · intro c' hc
    have hx := hl c' hc
    obtain ⟨μ,hm,he',_⟩ := hc
    exact abs_lt.mpr ⟨by linarith,by linarith [hu μ hm]⟩
  intro n hn
  have ha := density_blur p hb h ht ⟨hs.1.le,hs.2⟩ hh hn
  have hl' : 0 < ε / (t+1) := div_pos he hp
  exact ha.trans (by nlinarith [div_mul_cancel₀ ε hp.ne'])

/-- It suffices to prove the positive-channel theorem. No continuity of a
    choice of fixed points and no uniform convergence in graph size is assumed. -/
theorem hard_reduction (p : Dist Q) (h : ∀ z, 0 ≤ W z) (ht : 0 ≤ t)
    (positive : ∀ U : (Fin k → Q) → ℝ, (∀ z, 0 < U z) → SelectionLimit p U t) :
    SelectionLimit p W t := by
  obtain ⟨b,hb,hw⟩ := finite_cap W h
  obtain ⟨c,ho⟩ := optimum_exists (Valid.zero hb) hw ht p
  refine ho.selection hw hb ht (Metric.tendsto_nhds.mpr fun ε he => ?_)
  have he' : 0 < ε/3 := by positivity
  obtain ⟨s,hs,hc,hn⟩ := blur_estimate hb hw ht ho he'
  have hu : ∀ z, 0 < blur s W z := fun z =>
    hs.1.trans_le (soft_mem hb ⟨hs.1.le,hs.2⟩ (hw z)).1
  obtain ⟨d,hd,hlim⟩ := (positive (blur s W) hu).optimum
    (blur_mem hb hw ⟨hs.1.le,hs.2⟩) hb ht
  filter_upwards [Metric.tendsto_nhds.mp hlim _ he',eventually_gt_atTop 0] with n hl hpos
  rw [Real.dist_eq] at hl ⊢
  rcases abs_lt.mp (hc d hd) with ⟨h1,h2⟩
  rcases abs_lt.mp hl with ⟨h3,h4⟩
  rcases abs_le.mp (hn n hpos) with ⟨h5,h6⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end
end Selection

