module
public import ModuleSAT.Propagate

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

def quotientMaps (p : Dist (G →+ F)) (H : AddSubgroup F) :=
  p.image (fun α => (QuotientAddGroup.mk' H).comp α)

theorem AllOnto.modulo (hp : AllOnto p) (H : AddSubgroup F) : AllOnto (quotientMaps p H) := by
  intro α hα
  obtain ⟨β,hβ,rfl⟩ := image_pos.mp hα
  exact (QuotientAddGroup.mk'_surjective H).comp (hp β hβ)

theorem quotient_product (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) :
    quotientLaw (iid p k) H = iid (quotientMaps p H) k := by
  apply Dist.ext_E
  intro f
  rw [quotientLaw,quotientMaps,Dist.image_E,← iid_map]
  rfl

theorem mod_pair {L : AddSubgroup (F ⧸ H)} :
    Pairing (quotientMaps p H) K L ↔ Pairing p K (L.comap (QuotientAddGroup.mk' H)) := by
  constructor
  · intro he α hα
    rw [AddSubgroup.comap_comap]
    exact he _ (image_pos.mpr ⟨α,hα,rfl⟩)
  intro he β hβ
  obtain ⟨α,hα,rfl⟩ := image_pos.mp hβ
  exact he α hα

theorem mod_hull (p : Dist (G →+ F)) (H : AddSubgroup F) :
    (remnant (quotientMaps p H)).comap (QuotientAddGroup.mk' H) = hull p H := by
  let quo := QuotientAddGroup.mk' H
  have hh : quo.ker ≤ hull p H := by rw [QuotientAddGroup.ker_mk'];exact hull_contains p H
  obtain ⟨K,hK⟩ := hull_pair p H
  have hk : Pairing (quotientMaps p H) K ((hull p H).map quo) := by
    rw [mod_pair,AddSubgroup.comap_map_eq_self hh]
    exact hK
  obtain ⟨L,hL⟩ := remnant_pair (quotientMaps p H)
  refine le_antisymm ((AddSubgroup.comap_mono (f := quo) (remnant_le hk)).trans_eq
    (AddSubgroup.comap_map_eq_self hh)) (hull_min ?_ (mod_pair.mp hL))
  exact (QuotientAddGroup.ker_mk' H).ge.trans ((QuotientAddGroup.mk' H).ker_le_comap _)

theorem mod_cost (p : Dist (G →+ F)) (H : AddSubgroup F) :
    cost ⊤ (remnant (quotientMaps p H)) = cost ⊤ (hull p H) := by
  have he := slice_cost ⊤ (QuotientAddGroup.mk' H) (remnant (quotientMaps p H))
  rw [AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective H),
    mod_hull,sup_cost] at he
  exact he

theorem first_pressure (hp : AllOnto p) (hk : 3 ≤ k) (H : AddSubgroup F) :
    ∃ s > xorThreshold k, ∀ t ∈ Set.Icc (0:ℝ) s,
      pressure (iid p k) H t = (hsize (hull p H) - hsize (hull p ⊥)) * xorLoss k t := by
  obtain ⟨s,hs,hh⟩ := first_branch hp hk
  obtain ⟨r,hr,hg⟩ := first_branch (hp.modulo H) hk
  refine ⟨min s r,lt_min hs hr,fun t ht => ?_⟩
  rw [pressure_eq,quotient_product,hh t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩,
    hg t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩,mod_cost,hull_bot,
    cost,cost,top_inf_eq,top_inf_eq]
  ring

theorem first_simultaneous (hp : AllOnto p) (hk : 3 ≤ k) :
    ∃ s > xorThreshold k, ∀ H : AddSubgroup F, ∀ t ∈ Set.Icc (0:ℝ) s,
      pressure (iid p k) H t = (hsize (hull p H) - hsize (hull p ⊥)) * xorLoss k t := by
  choose s hs he using first_pressure hp hk
  obtain ⟨H,_,hh⟩ := exists_min_image univ s univ_nonempty
  exact ⟨s H,hs H,fun J t ht => he J t ⟨ht.1,ht.2.trans (hh _ (mem_univ _))⟩⟩

end
end ModuleSAT

