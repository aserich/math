module
public import ModuleSAT.TwoReduction

@[expose] public section
namespace ModuleSAT.TwoForm
open Filter Topology
noncomputable section

theorem critical_le {G F G' F' : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup G']
    [AddCommGroup F'] [Fintype F] [Fintype G] [Fintype F'] [Fintype G']
    {p : Dist (G →+ F)} {q : Dist F} {p' : Dist (G' →+ F')} {q' : Dist F'}
    {k : ℕ} (hk : 3 ≤ k) (hc : ∀ z, targets p q k z ≠ ⊥) (hc' : ∀ z, targets p' q' k z ≠ ⊥)
    (he : ∀ n m, satProb p q k (n+1) m = satProb p' q' k (n+1) m) :
    critical p q k ≤ critical p' q' k := by
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := exists_between h
  have hd := count_density ((critical_mem hc').1.trans hs.le)
  have hl := below_threshold hc hk hd hs'
  simp_rw [he] at hl
  exact one_ne_zero (tendsto_nhds_unique hl (above_threshold hc' hk hd hs))

variable {F : Type} [Field F] [Fintype F] {ρ : ℝ} {k : ℕ}

/-- The two-form ring in coefficient coordinates. Use X and Y in TwoRing,
    and the strict test with exponentials in TwoPotential. The right-side
    probabilities can be arbitrary on their prescribed two-point support. -/
theorem sharp (hr : ρ ∈ Set.Icc (0:ℝ) 1) (Q : Dist (AlgebraXY F))
    (hQ : ∀ w, 0 < Q w ↔ w = 0 ∨ w = X F * Y F) (hk : 3 ≤ k) :
    let P := (toss hr).image (coefficient F)
    FiniteRing.alpha P Q k = 1 ∧ 0 < cutoff k ρ ∧
    FiniteRing.beta P Q k = cutoff k ρ ∧ FiniteRing.transition P Q k (cutoff k ρ) := by
  intro P
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.prime_ringChar F⟩
  obtain ⟨χ,hχ⟩ := retract F p
  have hv := reduced_varied hQ hχ
  have hv' : varied Q := by
    refine ⟨0,X F*Y F,(hQ _).mpr (.inl rfl),(hQ _).mpr (.inr rfl),?_⟩
    intro he
    have := congrArg (reduced χ) he
    rw [reduced_zero,reduced_one hχ] at this
    exact zero_ne_one this
  have h₁ := hv'.nonzero (FiniteRing.maps P) k
  have h₂ := hv.nonzero (pair (ZMod p) hr) k
  have he (n m : ℕ) : satProb (FiniteRing.maps P) Q k (n+1) m =
      satProb (pair (ZMod p) hr) (Q.image (reduced χ)) k (n+1) m := by
    rw [← Statement.probability_eq,← FiniteRing.probability_eq]
    exact probability_reduction hr hQ hχ _ _ _
  have ht := le_antisymm (critical_le hk h₁ h₂ he)
    (critical_le hk h₂ h₁ (fun n m => (he n m).symm))
  have hs : scalar (ZMod p) := prime_scalar
  obtain ⟨hpos,hprob⟩ := hs.transition hr hv hk
  have hbeta : FiniteRing.beta P Q k = cutoff k ρ := by
    rw [FiniteRing.beta,Statement.threshold_eq,ht,hs.formula hr hv hk]
  refine ⟨(FiniteRing.positive P Q k hk ((FiniteRing.no_constant P Q k).mpr h₁)).mp ?_,
    hpos,hbeta,?_⟩
  · rw [← hbeta,FiniteRing.beta] at hpos
    exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  simp only [FiniteRing.transition,FiniteRing.probability_eq,Statement.probability_eq,he]
  exact hprob

end
end ModuleSAT.TwoForm
