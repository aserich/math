module
public import Cycles.EdgeCut

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable (G : Graph) (d : ℕ)

def light := univ.filter (fun e : G.E => ∀ v, G.hasEnd e v → (G.star v).card ≤ d)
abbrev cutGraph := G.retain (G.light d)

theorem cut_degree : (G.cutGraph d).bounded d := by
  intro v
  by_cases hv : (G.star v).card ≤ d
  · refine (card_le_card_of_injOn Subtype.val (t := G.star v) ?_ (Subtype.val_injective.injOn)).trans hv
    exact fun _ he => star_iff.mpr ((star_iff (G := G.cutGraph d)).mp he)
  have he : (G.cutGraph d).star v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hv ((mem_filter.mp e.property).2 v ((star_iff (G := G.cutGraph d)).mp he))
  simp [he]

def degreeTail :=
  (∑ v ∈ univ.filter (fun v => d < (G.star v).card), ((G.star v).card:ℝ)) / G.n

theorem lost_edges : ((univ \ G.light d).card:ℝ) / G.n ≤ G.degreeTail d := by
  let T := univ.filter (fun v => d < (G.star v).card)
  have hs : univ \ G.light d ⊆ T.biUnion G.star := by
    intro e he
    have ht : ¬ ∀ v, G.hasEnd e v → (G.star v).card ≤ d :=
      fun ht => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,ht⟩)
    push Not at ht
    obtain ⟨v,hv,hv'⟩ := ht
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv'⟩,star_iff.mpr hv⟩
  refine div_le_div_of_nonneg_right ?_ G.n_pos.le
  exact_mod_cast (card_le_card hs).trans (card_biUnion_le)

theorem cut_adj (v u : G.V) :
    (G.cutGraph d).adjacent v u ↔
      G.adjacent v u ∧ (G.star v).card ≤ d ∧ (G.star u).card ≤ d := by
  constructor
  · rintro ⟨h,e,hv,hu⟩
    have hh := (mem_filter.mp e.property).2
    exact ⟨⟨h,e.val,hv,hu⟩,hh v hv,hh u hu⟩
  rintro ⟨⟨hn,e,hv,hu⟩,hv',hu'⟩
  have he : e ∈ G.light d := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro z hz
    rcases ends_unique hv hu hn with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases hz with hz|hz <;> first | rwa [← hz,h1] | rwa [← hz,h2]
  exact ⟨hn,⟨e,he⟩,hv,hu⟩

variable {G} {H : Graph} {v u a : G.V} {w z c : H.V} {r k : ℕ}
  {R : G.V → H.V → Prop}

theorem cut_near (h : Near (G.cutGraph d).adjacent v k u) : Near G.adjacent v k u :=
  h.map (f := id) (fun _ _ e => ((G.cut_adj d _ _).mp e).1)

theorem star_iso (h : Isometry G.adjacent H.adjacent v w (r+1) R)
    (he : R u z) (hn : Near G.adjacent v r u) : (G.star u).card = (H.star z).card := by
  obtain ⟨_,hi⟩ := incidence (h.sub he hn (le_refl (r+1)))
  exact (star_match hi le_rfl).card

theorem cut_move (h : Isometry G.adjacent H.adjacent v w (r+1) R)
    (he : R u z) (he' : R a c) (hn : Near G.adjacent v r u) (hn' : Near G.adjacent v r a) :
    (G.cutGraph d).adjacent u a ↔ (H.cutGraph d).adjacent z c := by
  rw [cut_adj,cut_adj,h.moves he he',star_iso h he hn,star_iso h he' hn']

theorem cut_forward (h : Isometry G.adjacent H.adjacent v w (r+1) R)
    (hk : k ≤ r) (hu : Near (G.cutGraph d).adjacent v k u) :
    ∃ z, R u z ∧ Near (H.cutGraph d).adjacent w k z := by
  induction hu with
  | self => exact ⟨_,h.root,.self _⟩
  | hop ha e ih =>
    obtain ⟨z,he,hz⟩ := ih (by omega)
    have hn := (cut_near d (ha.hop e)).mono hk
    obtain ⟨c,hc⟩ := h.matched.fwd _ (mem_region.mpr (hn.mono (Nat.le_succ _)))
    exact ⟨c,hc,hz.hop ((cut_move d h he hc ((cut_near d ha).mono (by omega)) hn).mp e)⟩

theorem cut_iso (h : Isometry G.adjacent H.adjacent v w (r+1) R) :
    same r ⟨G.cutGraph d,v⟩ ⟨H.cutGraph d,w⟩ := by
  let A := region (G.cutGraph d).adjacent v r
  let B := region (H.cutGraph d).adjacent w r
  have ha : A ⊆ region G.adjacent v (r+1) := fun _ hx =>
    mem_region.mpr ((cut_near d (mem_region.mp hx)).mono (Nat.le_succ _))
  have hb : B ⊆ region H.adjacent w (r+1) := fun _ hx =>
    mem_region.mpr ((cut_near d (mem_region.mp hx)).mono (Nat.le_succ _))
  have he {u z} (e : R u z) : u ∈ A ↔ z ∈ B := by
    constructor
    · intro hu
      obtain ⟨_,e',hn⟩ := cut_forward d h le_rfl (mem_region.mp hu)
      exact mem_region.mpr (h.matched.uniq e' e ▸ hn)
    intro hz
    obtain ⟨_,e',hn⟩ := cut_forward d h.symm le_rfl (mem_region.mp hz)
    exact mem_region.mpr (h.matched.inj e' e ▸ hn)
  exact ⟨_,h.matched.restrict ha hb he,⟨h.root,mem_region.mpr (.self _)⟩,
    fun e f => cut_move d h e.1 f.1 (cut_near d (mem_region.mp e.2))
      (cut_near d (mem_region.mp f.2))⟩

end
end Cycles.Graph
