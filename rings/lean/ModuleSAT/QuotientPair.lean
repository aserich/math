module
public import ModuleSAT.Pool

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

def AllOnto (p : Dist (G →+ F)) := ∀ α, 0 < p α → Function.Surjective α
def Pairing (p : Dist (G →+ F)) (K : AddSubgroup G) (J : AddSubgroup F) :=
  ∀ α, 0 < p α → J.comap α = K

theorem AllOnto.full (hp : AllOnto p) (k : ℕ) : FullMaps (iid p k) :=
  fun _ ha i => AddSubgroup.map_top_of_surjective _ (hp _ (iid_positive.mp ha i))

theorem Pairing.common (he : Pairing p K J) (hp : AllOnto p) : Common p K J := by
  intro α hα
  rw [← he _ hα,AddSubgroup.map_comap_eq,AddMonoidHom.range_eq_top.mpr (hp α hα),
    top_inf_eq]

theorem Pairing.project (he : Pairing p K J) (hp : AllOnto p)
    (hk : 2 ≤ k) (ht : 0 ≤ t) :
    rankLoss (quotientLaw (iid p k) J) t = log (Nat.card (F ⧸ J)) * xorLoss k t := by
  apply ((hp.full k).quotient J).common_kernel (K := K) hk ht
  intro a ha i
  obtain ⟨b,hb,rfl⟩ := image_pos.mp ha
  change ((QuotientAddGroup.mk' J).ker.comap (b i)) = K
  rw [QuotientAddGroup.ker_mk']
  exact he _ (iid_positive.mp hb i)

theorem Pairing.lower (he : Pairing p K J) (hp : AllOnto p)
    (hk : 2 ≤ k) (ht : 0 ≤ t) (H : AddSubgroup F) :
    cost H J * xorLoss k t ≤ pressure (iid p k) H t :=
  (hp.full k).project hk ht (he.project hp hk ht) H

/-- Two arbitrary supported maps can be placed in one mark. -/
theorem Component.pairing (he : Component (iid p k) K) (hk : 2 ≤ k) :
    ∃ J, Pairing p K J := by
  obtain ⟨α,hα⟩ := p.positive
  refine ⟨K.map α,fun β hβ => ?_⟩
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hn : i ≠ j := by simp [i,j]
  let a := fun l => if l = j then β else α
  have ha : 0 < iid p k a := iid_positive.mpr fun l => by dsimp [a];split <;> assumption
  obtain ⟨J,hJ⟩ := he a ha
  have h₁ := (hJ i).1
  have h₂ := (hJ j).2
  simp only [a,ite_eq_right hn,ite_eq_left rfl] at h₁ h₂
  rw [h₁,h₂]

def remnant (p : Dist (G →+ F)) :=
  sInf {J : AddSubgroup F | ∃ K : AddSubgroup G, Pairing p K J}

theorem remnant_le (he : Pairing p K J) : remnant p ≤ J := sInf_le ⟨K,he⟩

theorem remnant_pair (p : Dist (G →+ F)) : ∃ K, Pairing p K (remnant p) := by
  obtain ⟨α,ha⟩ := p.positive
  refine ⟨(remnant p).comap α,fun β hb => ?_⟩
  rw [remnant,sInf_eq_iInf',AddSubgroup.comap_iInf,AddSubgroup.comap_iInf]
  refine iInf_congr fun z => ?_
  obtain ⟨K,hK⟩ := z.property
  exact (hK β hb).trans (hK α ha).symm

end
end ModuleSAT

