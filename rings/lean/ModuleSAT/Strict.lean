module
public import ModuleSAT.FirstTransition

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

theorem critical_floor (hc : ∀ z, targets p q k z ≠ ⊥) (hl : linearCase p q k)
    (hk : 2 ≤ k) : xorThreshold k ≤ critical p q k := by
  obtain ⟨z,J,⟨K,hK⟩,hh⟩ := hl
  have ht := (xor_positive hk).le
  exact le_csSup (rates_bounded hc) ⟨ht,z,(hK.shared k).zero hk ht hh (xor_first hk)⟩

theorem AllOnto.linear (hp : AllOnto p) (q : Dist F) (k : ℕ) : linearCase p q k :=
  ⟨0,⊤,⟨⊤,fun α hα => AddSubgroup.map_top_of_surjective _ (hp α hα)⟩,le_top⟩

theorem AllOnto.strict_iff (hp : AllOnto p) (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k) :
    xorThreshold k < critical p q k ↔ ∃ z, targets p q k z ≤ remnant p := by
  obtain ⟨K,hK⟩ := remnant_pair p
  have hk' : 2 ≤ k := by omega
  constructor
  · intro ht
    obtain ⟨hh,z,hz⟩ := critical_mem hc
    refine ⟨z,Classical.byContradiction fun h => ?_⟩
    exact (mul_pos (log_two.trans_le (cost_ge h)) (xor_above hk' ht)).not_ge
      ((hK.lower hp hk' hh _).trans_eq hz)
  rintro ⟨z,hz⟩
  obtain ⟨s,hs,hh⟩ := remnant_delay hp hk
  have ht := ((xor_positive hk').trans hs).le
  exact hs.trans_le (le_csSup (rates_bounded hc) ⟨ht,z,le_antisymm
    ((pressure_sub _ ht hz).trans_eq hh) (pressure_nn _ _ ht)⟩)

theorem AllOnto.equal_iff (hp : AllOnto p) (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k) :
    critical p q k = xorThreshold k ↔ ∀ z, ¬ targets p q k z ≤ remnant p := by
  rw [le_antisymm_iff,and_iff_left (critical_floor hc (hp.linear q k) (by omega)),
    ← not_lt,hp.strict_iff hc hk,not_exists]

theorem critical_isos (hp : Isos (iid p k)) (hc : ∀ z, targets p q k z ≠ ⊥)
    (hk : 2 ≤ k) : critical p q k = xorThreshold k := by
  have he : feasibleRates p q k = xorBand k := by
    ext t
    by_cases ht : 0 ≤ t
    · simp only [feasibleRates,Set.mem_ofPred_eq,ht,true_and,xor_test hk ht]
      exact ⟨by rintro ⟨z,hz⟩;exact (hp.zero_iff hk ht (hc z)).mp hz,
        fun h => ⟨0,(hp.zero_iff hk ht (hc 0)).mpr h⟩⟩
    simp [feasibleRates,xorBand,ht]
  rw [critical,he,xorThreshold]

end
end ModuleSAT

