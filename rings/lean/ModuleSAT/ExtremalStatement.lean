module
public import ModuleSAT.FirstLaw

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

namespace Statement
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] {k : ℕ}

-- All rates here count rows per input. The original paper counts incidences.
def X (k : ℕ) (t : ℝ) :=
  sSup ((fun u : ℝ => t * (k * u^(k-1)) - (1 - exp (-(t * (k * u^(k-1)))))
    - (k-1:ℝ) * t * u^k) '' Set.Icc (0:ℝ) 1)

def binaryThreshold (k : ℕ) := sSup {t : ℝ | 0 ≤ t ∧ X k t = 0}

theorem binary_eq (hk : 2 ≤ k) : binaryThreshold k = xorThreshold k := by
  apply congrArg sSup
  ext t
  by_cases ht : 0 ≤ t
  · simp only [Set.mem_ofPred_eq,ht,true_and,xor_test hk ht];rfl
  simp [xorBand,ht]

theorem extremal [Finite G] [Finite F] (hk : 3 ≤ k) (w : Marks G F k)
    (hw : ∀ a, 0 < w a → ∀ i, Function.Surjective (a i)) :
    let L := fun t => maximum w t - log (Nat.card G) + t * log (Nat.card F)
    (∀ t ≥ 0, L t ≤ log (Nat.card F) * X k t) ∧
    ((∀ t > binaryThreshold k, 0 < L t) ↔
      ∃ K : AddSubgroup G, K ≠ ⊤ ∧ ∀ a, 0 < w a → ∃ J : AddSubgroup F,
        ∀ i, J.comap (a i) = K) := by
  intro L
  have hp : FullMaps w := fun a ha i => AddSubgroup.map_top_of_surjective _ (hw _ ha i)
  have hk' : 2 ≤ k := by omega
  have he (t : ℝ) (ht : 0 ≤ t) : L t = rankLoss w t := by simp [L,maximum_eq _ ht,rankLoss]
  refine ⟨fun t ht => by rw [he t ht];exact hp.bound hk' ht,?_⟩
  rw [binary_eq hk']
  constructor
  · intro h
    obtain ⟨K,hn,hK⟩ := (hp.onset hk).mp (fun s hs => by
      rw [← he s ((xor_positive hk').trans hs).le];exact h s hs)
    refine ⟨K,hn,fun a ha => ?_⟩
    obtain ⟨J,hJ⟩ := hK _ ha
    exact ⟨J,fun i => (hJ i).2⟩
  rintro ⟨K,hn,hK⟩ t ht
  rw [he t ((xor_positive hk').trans ht).le]
  refine (hp.onset hk).mpr ⟨K,hn,fun a ha => ?_⟩ t ht
  obtain ⟨J,hJ⟩ := hK _ ha
  exact ⟨J,fun i => ⟨by rw [← hJ i,AddSubgroup.map_comap_eq,
    AddMonoidHom.range_eq_top.mpr (hw a ha i),top_inf_eq],hJ i⟩⟩

variable [Fintype G] [Fintype F] (p : Dist (G →+ F)) (q : Dist F)

theorem worst (hk : 3 ≤ k) (hc : ∀ z, H p q k z ≠ ⊥) (hl : 0 < threshold p q k) :
    binaryThreshold k ≤ threshold p q k := by
  rw [threshold_eq] at hl
  have hk' : 2 ≤ k := by omega
  rw [binary_eq hk',threshold_eq]
  exact critical_floor hc ((critical_positive hc hk).mp hl) hk'

theorem exact_test (hk : 3 ≤ k) (hp : ∀ a, 0 < p a → Function.Surjective a)
    (hc : ∀ z, H p q k z ≠ ⊥) :
    (binaryThreshold k < threshold p q k ↔ ∃ z, H p q k z ≤ hull p ⊥) ∧
    ∃ s > binaryThreshold k, ∀ A : AddSubgroup F, ∀ t ∈ Set.Icc (0:ℝ) s,
      D p k A t = (log (Nat.card (hull p A)) - log (Nat.card (hull p ⊥))) * X k t := by
  rw [binary_eq (by omega : 2 ≤ k),threshold_eq]
  obtain ⟨s,hs,hh⟩ := first_simultaneous hp hk
  refine ⟨by rw [hull_bot];exact AllOnto.strict_iff hp hc hk,s,hs,fun A t ht => ?_⟩
  simp only [D,maximum_eq _ ht.1]
  exact hh A t ht
end Statement

end
end ModuleSAT

