module
public import ModuleSAT.QuotientPair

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

def insideMaps (p : Dist (G →+ F)) (K : AddSubgroup G) (J : AddSubgroup F) :=
  p.image (inside K J)

theorem inside_product (p : Dist (G →+ F)) (k : ℕ) (K : AddSubgroup G) (J : AddSubgroup F) :
    insideLaw (iid p k) K J = iid (insideMaps p K J) k := by
  apply Dist.ext_E
  intro f
  rw [insideLaw,insideMaps,Dist.image_E,← iid_map]

omit [Finite G] [Finite F] in
theorem inside_preimage (h : K.map α = J) (hh : J.comap α = K) (U : AddSubgroup J) :
    (U.map J.subtype).comap α = (U.comap (inside K J α)).map K.subtype := by
  ext x
  rw [AddSubgroup.mem_comap]
  constructor
  · intro hx
    have hu : x ∈ K := by
      rw [← hh,AddSubgroup.mem_comap]
      exact AddSubgroup.map_subtype_le _ hx
    refine AddSubgroup.mem_map.mpr ⟨⟨x,hu⟩,?_,rfl⟩
    rw [AddSubgroup.mem_comap]
    obtain ⟨y,hy,he⟩ := AddSubgroup.mem_map.mp hx
    rw [show inside K J α ⟨x,hu⟩ = y from J.subtype_injective
      ((inside_apply h _).trans he.symm)]
    exact hy
  intro hx
  obtain ⟨u,hu,rfl⟩ := AddSubgroup.mem_map.mp hx
  exact AddSubgroup.mem_map.mpr ⟨_,hu,inside_apply h u⟩

theorem Pairing.pull (he : Pairing p K J) (hp : AllOnto p)
    {V : AddSubgroup K} {U : AddSubgroup J} (h : Pairing (insideMaps p K J) V U) :
    Pairing p (V.map K.subtype) (U.map J.subtype) := by
  intro α hα
  have hc : 0 < insideMaps p K J (inside K J α) := image_pos.mpr ⟨α,hα,rfl⟩
  rw [inside_preimage (he.common hp _ hα) (he _ hα),h _ hc]

theorem remnant_trivial (hp : AllOnto p) (hK : Pairing p K (remnant p)) (hk : 2 ≤ k)
    {V : AddSubgroup K} (he : Component (insideLaw (iid p k) K (remnant p)) V) :
    V = ⊤ := by
  rw [inside_product] at he
  obtain ⟨U,hU⟩ := he.pairing hk
  have hu : U = ⊤ := by
    apply AddSubgroup.map_injective (remnant p).subtype_injective
    rw [AddSubgroup.map_top,AddSubgroup.range_subtype]
    exact le_antisymm (AddSubgroup.map_subtype_le _) (remnant_le (hK.pull hp hU))
  obtain ⟨a,ha⟩ := (insideMaps p K (remnant p)).positive
  rw [← hU a ha,hu,AddSubgroup.comap_top]

/-- Every equation in the remaining subgroup can still be met on an
    open interval beyond the binary XORSAT transition. -/
theorem remnant_delay (hp : AllOnto p) (hk : 3 ≤ k) :
    ∃ s > xorThreshold k, pressure (iid p k) (remnant p) s = 0 := by
  obtain ⟨K,hK⟩ := remnant_pair p
  have he := (hK.common hp).shared k
  obtain ⟨s,hs,hh⟩ := he.full.delay hk (fun _ => remnant_trivial hp hK (by omega))
  have ht := ((xor_positive (by omega : 2 ≤ k)).trans hs).le
  refine ⟨s,hs,le_antisymm ?_ (pressure_nn _ _ ht)⟩
  rw [← hh,← pressure_top _ ht]
  apply le_of_tendsto_of_tendsto (deficit_mean _ _ (count_density ht))
    (deficit_mean _ _ (count_density ht))
  exact Eventually.of_forall fun _ =>
    div_le_div_of_nonneg_right (he.finite le_rfl _ _) (by positivity)

end
end ModuleSAT

