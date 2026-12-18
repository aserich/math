module
public import Cycles.IndexedRule

@[expose] public section
namespace Cycles.Indexed
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {G : Indexed} {a b c d i j k l r s v w x y : ℕ} {e : Link}

variable (G) (p : EdgeRule s) (z : Sample Link)
abbrev marked (v r : ℕ) := (p.use (G.cut v r).net).chosen (G.restrict v r z)
abbrev within (v r k : ℕ) := (G.cut v r).layer (G.marked p z v r) (G.center v r) k

variable {G p z}

theorem close_raw (h : Near (G.step p z) v k x) : Near G.adj v k x := by
  induction h with
  | self => exact .self _
  | hop _ e ih =>
    obtain ⟨_,he,hu,hw⟩ := e
    have hh := reach_both he.1 hu ih
    rcases hw with rfl|rfl
    · exact hh.1
    · exact hh.2

theorem layer_open {t : (G.cut v r).V}
    (h : t ∈ G.within p z v r k) (hr : k + (2*s+2) ≤ r) :
    Near (G.step p z) v k t.val := by
  rw [within,Graph.mem_layer] at h
  induction h with
  | self => exact .self _
  | hop _ e ih =>
    obtain ⟨f,hf,hu,hw⟩ := e
    have hx := ih (by omega)
    have ha := reach_both (mem_edges.mp f.property).2 (incident.mp hu) (close_raw hx)
    exact hx.hop ⟨f.val,(chosen_iff p z f ha.1 hr).mp hf,incident.mp hu,incident.mp hw⟩

theorem layer_inside (hr : k + (2*s+2) ≤ r) :
    (fun t : (G.cut v r).V => t.val) '' ↑(G.within p z v r k) ⊆ G.component p z v := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨k,layer_open ht hr⟩

theorem layer_covers (hr : k+1 + (2*s+2) ≤ r)
    (hk : (G.within p z v r k).card ≤ k) :
    G.component p z v ⊆ (fun t : (G.cut v r).V => t.val) '' ↑(G.within p z v r k) := by
  rintro u ⟨n,h⟩
  induction h with
  | self => exact ⟨G.center v r,Graph.mem_layer.mpr (.self _),rfl⟩
  | @hop n x y _ e ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    obtain ⟨f,hf,hx,hy⟩ := e
    have ha := close_raw (layer_open ht (by omega))
    have hm := reach_both hf.1 hx ha
    let a : (G.cut v r).E := ⟨f,reach_edge hf.1 hx ha (by omega)⟩
    have hy' : y ∈ G.disk v r := by
      rcases hy with rfl|rfl
      · exact mem_disk.mpr (hm.1.mono (by omega))
      · exact mem_disk.mpr (hm.2.mono (by omega))
    refine ⟨⟨y,hy'⟩,?_,rfl⟩
    change _ ∈ (G.cut v r).layer _ _ _
    rw [Graph.layer_exact hk]
    have hu := Graph.mem_comp.mp (Graph.layer_sub _ _ _ ht)
    apply Graph.mem_comp.mpr
    exact hu.trans (Graph.step.conn ⟨a,(chosen_iff p z a hm.1 hr).mpr hf,
      incident.mpr hx,incident.mpr hy⟩)

theorem exact_card (hr : k+1 + (2*s+2) ≤ r)
    (hk : (G.within p z v r k).card ≤ k) :
    (G.component p z v).ncard = (G.within p z v r k).card := by
  rw [Set.Subset.antisymm (layer_covers hr hk) (layer_inside (by omega)),
    Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- The inverse of the cardinality of the actual open component.
The infinite case uses the zero convention. -/
def reciprocal (G : Indexed) (p : EdgeRule s) (z : Sample Link) (v : ℕ) : ℝ :=
  1 / ((G.component p z v).ncard : ℝ)

theorem infinite_zero (h : (G.component p z v).Infinite) : G.reciprocal p z v = 0 := by
  simp [reciprocal,h.ncard]

theorem finite_inverse (h : (G.component p z v).Finite) :
    G.reciprocal p z v = 1 / (h.toFinset.card:ℝ) ∧ 0 < G.reciprocal p z v := by
  have hp := (Set.ncard_pos h).mpr (show (G.component p z v).Nonempty from ⟨v,0,.self _⟩)
  rw [reciprocal,← Set.ncard_coe_finset,h.coe_toFinset]
  exact ⟨rfl,by positivity⟩

theorem cutoff (hr : k+1 + (2*s+2) ≤ r) (hk : 0 < k) :
    G.reciprocal p z v - (G.cut v r).reciprocal (G.marked p z v r) (G.center v r) k ∈
      Set.Icc (0:ℝ) (1/k) := by
  rw [Graph.reciprocal]
  split
  next h =>
    rw [reciprocal,exact_card hr h,sub_self]
    exact ⟨le_rfl,by positivity⟩
  next h =>
    rw [sub_zero]
    rcases (G.component p z v).finite_or_infinite with hf|hf
    · have he := Set.ncard_le_ncard (layer_inside (r:=r) (k:=k) (by omega)) hf
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at he
      have hh := (le_of_not_ge h).trans he
      rw [reciprocal]
      exact ⟨by positivity,one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hh)⟩
    · rw [infinite_zero hf]
      exact ⟨le_rfl,by positivity⟩

end
end Cycles.Indexed
