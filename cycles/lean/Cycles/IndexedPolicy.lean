module
public import Cycles.IndexedBall
public import Mathlib.Probability.ProductMeasure

@[expose] public section
namespace Cycles.Indexed
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {G : Indexed} {a b c d i j k l r s v w x y : ℕ} {e : Link}

/-- The vertex correspondence between overlapping windows preserves
the original vertex names. -/
def common (G : Indexed) (a i b j r : ℕ) (u : (G.cut a i).V)
    (x : (G.cut a i).V) (y : (G.cut b j).V) :=
  x.val = y.val ∧ Near G.adj u.val r x.val

theorem overlap {u : (G.cut a i).V} {z : (G.cut b j).V}
    (hu : Near G.adj a k u.val) (hz : Near G.adj b l z.val) (he : u.val = z.val)
    (hi : k+r ≤ i) (hj : l+r ≤ j) :
    Isometry (G.cut a i).adjacent (G.cut b j).adjacent u z r (G.common a i b j r u) := by
  refine ⟨⟨fun h => mem_region.mpr (from_raw h.2 hu hi),?_,?_,?_,
    fun h t => Subtype.ext (h.1.trans t.1.symm),fun h t => Subtype.ext (h.1.symm.trans t.1)⟩,
    ⟨he,.self _⟩,?_⟩
  · intro x y h
    apply mem_region.mpr
    apply from_raw _ hz hj
    rw [← h.1,← he]
    exact h.2
  · intro x hx
    have hh := to_raw (mem_region.mp hx)
    have hm : x.val ∈ G.disk b j := mem_disk.mpr ((hz.trans (he ▸ hh)).mono hj)
    exact ⟨⟨_,hm⟩,rfl,hh⟩
  · intro y hy
    have hh := to_raw (mem_region.mp hy)
    rw [← he] at hh
    have hm : y.val ∈ G.disk a i := mem_disk.mpr ((hu.trans hh).mono hi)
    exact ⟨⟨_,hm⟩,rfl,hh⟩
  · intro x y p t hx hy
    rw [adj_iff,adj_iff,hx.1,hy.1]

theorem same_edge {u : (G.cut a i).V} {t : (G.cut a i).E} {f : (G.cut b j).E}
    (h : (G.cut a i).pairs (G.cut b j) (G.common a i b j r u) t f) :
    t.val = f.val := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact Prod.ext h.1 h'.1
  · have ha : t.val.1 = f.val.2 := h.1
    have hb : t.val.2 = f.val.1 := h'.1
    have hh := (mem_edges.mp t.property).2.1
    rw [ha,hb] at hh
    exact False.elim ((mem_edges.mp f.property).2.1.not_ge hh.le)

/-- Independent priorities and sampling uniforms on all potential edges.
Both fields are read at the increasing ordering of their endpoints. -/
abbrev random : Measure (Link → ℝ) := Measure.infinitePi (fun _ => Labels.unitLaw)
abbrev iid : Measure (Sample Link) := random.prod random

def restrict (G : Indexed) (v r : ℕ) (z : Sample Link) : Sample (G.cut v r).E :=
  (z.1 ∘ Subtype.val,z.2 ∘ Subtype.val)

theorem restrict_law (G : Indexed) (v r : ℕ) :
    MeasurePreserving (G.restrict v r) iid (labels (G.cut v r).E) := by
  have ht : MeasurePreserving (fun z : Link → ℝ => (G.edges v r).restrict z) random
      (Labels.cube (G.cut v r).E) :=
    ⟨(G.edges v r).measurable_restrict,Measure.infinitePi_map_restrict _⟩
  exact ht.prod ht

theorem agree (z : Sample Link) {u : (G.cut a i).V} {t : (G.cut b j).V}
    (hu : Near G.adj a k u.val) (ht : Near G.adj b l t.val) (he : u.val = t.val)
    (hi : k + (2*s+2) ≤ i) (hj : l + (2*s+2) ≤ j) (p : EdgeRule s)
    {α : (G.cut a i).E} {β : (G.cut b j).E}
    (h : α.val = β.val) (hα : α.val.1 = u.val) :
    (p.use (G.cut a i).net).prob (G.restrict a i z) α =
      (p.use (G.cut b j).net).prob (G.restrict b j z) β := by
  have hm := Graph.incidence_iso (overlap hu ht he hi hj)
  have hn := (Graph.hasEnd.left α).near.symm (G.cut a i).net.adj_symm
  have hu' : (G.cut a i).left α = u := Subtype.ext hα
  rw [hu'] at hn
  have hx : Near G.adj u.val (2*s+2) α.val.2 := by
    rw [← hα]
    exact (Near.one (mem_edges.mp α.property).2.2).mono (by omega)
  have hp := p.nearby hm (by omega : 1 + (2*s+1) ≤ _) hn (j := β)
    ⟨Or.inl ⟨⟨congrArg Prod.fst h, by change Near G.adj _ _ α.val.1; rw [hα]; exact .self _⟩,
      ⟨congrArg Prod.snd h,hx⟩⟩,hn.mono (by omega)⟩
    (w := G.restrict a i z) (z := G.restrict b j z) (by
      intro m n e
      have hh := same_edge (G:=G) (a:=a) (i:=i) (b:=b) (j:=j) (r:=2*s+2) (u:=u)
        (t:=m) (f:=n) e.1
      exact ⟨congrArg z.1 hh.symm,congrArg z.2 hh.symm⟩)
  rw [Policy.prob,Policy.prob,hp]

end
end Cycles.Indexed
