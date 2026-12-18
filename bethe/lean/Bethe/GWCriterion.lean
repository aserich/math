module
public import Bethe.GWGrowth

@[expose] public section
namespace Bethe.GW.Growth
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {k : A → ℕ} (hk : Measurable k) {p x y : ℝ}

include hk

theorem derivative_bound (hp : UnitProb p)
    (h : ∀ x, 0 < x → UnitProb x → next μ k p x ≤ x) : mean μ k p ≤ 1 := by
  let f (n : ℕ) (a : A) := ENNReal.ofReal (rate p (Tree.bias n) (k a))
  have hm (n) : Measurable (f n) := (meas_discrete (rate p (Tree.bias n)) hk).ennreal_ofReal
  have he (n) : (∫⁻ a, f n a ∂μ) ≤ 1 := by
    have hu : UnitProb (Tree.bias n) := ⟨(Tree.bias_pos n).le,Tree.bias_le n⟩
    rw [show (∫⁻ a, f n a ∂μ) = _ from ratio μ hk hp hu (Tree.bias_pos n)]
    exact (ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (h _ (Tree.bias_pos n) hu)
      (Tree.bias_pos n).le)).trans_eq ENNReal.ofReal_one
  have ht (a) : Tendsto (fun n => f n a) atTop (𝓝 (ENNReal.ofReal (p*k a))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (rate_limit p (k a))
  have hh := lintegral_liminf_le (μ:=μ) (u:=atTop) hm
  simp_rw [fun a => (ht a).liminf_eq] at hh
  exact hh.trans (liminf_le_of_le (h:=fun b hb => by
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (he n)))

theorem strict_drop (hp : UnitProb p) (h₁ : p < 1) (hx : UnitProb x) (h₀ : 0 < x)
    (h : mean μ k p ≤ 1) : next μ k p x < x := by
  rcases hp.1.eq_or_lt with he|hp'
  · subst p
    simpa [next,chance] using h₀
  let a := 1-p*x
  let b := p*(p*x)
  have ha : 0 ≤ a := (miss hp hx).1
  have hb : 0 ≤ b := mul_nonneg hp.1 (mul_nonneg hp.1 hx.1)
  have hs : a+b < 1 := by
    have hh := mul_lt_of_lt_one_left (mul_pos hp' h₀) h₁
    unfold a b
    linarith
  have hm : Measurable fun z => ENNReal.ofReal (p*k z) :=
    (meas_discrete (fun i : ℕ => p*i) hk).ennreal_ofReal
  have he : ENNReal.ofReal (next μ k p x / x) ≤ ENNReal.ofReal (a+b) := by
    rw [← ratio μ hk hp hx h₀,ENNReal.ofReal_add ha hb]
    have hl := lintegral_mono (μ:=μ) (f:=fun z => ENNReal.ofReal (rate p x (k z)))
      (g:=fun z => ENNReal.ofReal a * ENNReal.ofReal (p*k z) + ENNReal.ofReal b)
      (fun z => (ENNReal.ofReal_le_ofReal (rate_cap hp hx (k z))).trans_eq
        (by rw [ENNReal.ofReal_add (mul_nonneg ha (mul_nonneg hp.1 (Nat.cast_nonneg _))) hb,
          ENNReal.ofReal_mul ha]))
    erw [lintegral_add_left ((measurable_const (a:=ENNReal.ofReal a)).mul hm),lintegral_const_mul _ hm,
      lintegral_const,measure_univ,mul_one] at hl
    exact hl.trans (add_le_add (mul_le_of_le_one_right bot_le h) le_rfl)
  exact (div_lt_one h₀).mp ((ENNReal.ofReal_le_ofReal_iff (add_nonneg ha hb)).mp he |>.trans_lt hs)

/-- Extinction, including criticality and infinite mean. -/
theorem criterion (hp : UnitProb p) (h₁ : p < 1) {f : ℕ → ℝ} (hf : ∀ n, UnitProb (f n))
    (h0 : f 0 = 1) (hs : ∀ n, f (n+1) = next μ k p (f n))
    (hl : Tendsto f atTop (𝓝 x)) : x = 0 ↔ mean μ k p ≤ 1 := by
  constructor
  · intro hx
    apply derivative_bound μ hk hp
    intro y hy hu
    by_contra! h
    have hy' (n) : y ≤ f n := by
      induction n with
      | zero => rw [h0]; exact hu.2
      | succ n ih =>
        rw [hs]
        exact h.le.trans (monotone μ hk hp hu (hf _) ih)
    exact hy.not_ge ((ge_of_tendsto' hl hy').trans_eq hx)
  intro hm
  have hx : UnitProb x := isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall hf)
  have he : x = next μ k p x := tendsto_nhds_unique
    ((hl.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall hs))
    (continuous_at μ hk hp hf hl)
  exact hx.1.eq_or_lt.resolve_right (fun h => (strict_drop μ hk hp h₁ hx h hm).ne he.symm) |>.symm

end
end Bethe.GW.Growth
