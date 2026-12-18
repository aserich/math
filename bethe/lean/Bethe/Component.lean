module
public import Bethe.Graph

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A : Finset G.E} {e : G.E} {v u : G.V}

theorem conn_insert_iff :
    G.conn (insert e A) v u ↔
    G.conn A v u ∨ (G.conn A v (G.left e) ∨ G.conn A v (G.right e)) ∧
      (G.conn A (G.left e) u ∨ G.conn A (G.right e) u) := by
  have up (x y : G.V) (h : G.conn A x y) := h.mono (subset_insert e A)
  constructor
  · intro h
    apply (h.closed (S := fun w => G.conn A v w ∨
        (G.conn A v (G.left e) ∨ G.conn A v (G.right e)) ∧
          (G.conn A (G.left e) w ∨ G.conn A (G.right e) w)) ?_).mp (Or.inl (.refl v))
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · have ha := conn.refl (A := A) (G.left f)
      have hb := conn.refl (A := A) (G.right f)
      tauto
    · have h1 := conn.edge hf
      have eq (w : G.V) : G.conn A w (G.left f) ↔ G.conn A w (G.right f) :=
        ⟨fun a => a.trans h1, fun a => a.trans h1.symm⟩
      simp only [eq]
  · have he := conn.edge (mem_insert_self e A)
    rintro (h|⟨h|h,p|p⟩)
    · exact up _ _ h
    · exact up _ _ (h.trans p)
    · exact (up _ _ h).trans (he.trans (up _ _ p))
    · exact (up _ _ h).trans (he.symm.trans (up _ _ p))
    · exact up _ _ (h.trans p)

theorem comp_insert_of_outside
    (h : v ∉ G.comp A (G.left e) ∪ G.comp A (G.right e)) :
    G.comp (insert e A) v = G.comp A v := by
  ext u
  simp only [mem_union, mem_comp] at h
  simp only [mem_comp, conn_insert_iff]
  exact ⟨fun p => p.elim id fun q => (h (q.1.imp conn.symm conn.symm)).elim, Or.inl⟩

theorem comp_insert_of_inside
    (h : v ∈ G.comp A (G.left e) ∪ G.comp A (G.right e)) :
    G.comp (insert e A) v = G.comp A (G.left e) ∪ G.comp A (G.right e) := by
  simp only [mem_union, mem_comp] at h
  ext u
  simp only [mem_union, mem_comp, conn_insert_iff]
  exact ⟨fun p => p.elim (fun q => h.imp (fun a => a.trans q) (fun a => a.trans q))
    (fun q => q.2), fun p => Or.inr ⟨h.imp conn.symm conn.symm,p⟩⟩

theorem comp_insert_of_conn (h : G.conn A (G.left e) (G.right e)) (v : G.V) :
    G.comp (insert e A) v = G.comp A v := by
  by_cases hv : v ∈ G.comp A (G.left e) ∪ G.comp A (G.right e)
  · rw [comp_insert_of_inside hv, h.comp_eq, union_idempotent]
    rw [h.comp_eq, union_idempotent] at hv
    exact (mem_comp.mp hv).comp_eq
  exact comp_insert_of_outside hv

theorem comp_disjoint (h : ¬ G.conn A v u) :
    Disjoint (G.comp A v) (G.comp A u) := by
  apply Finset.disjoint_left.mpr
  intro x h1 h2
  exact h ((mem_comp.mp h1).trans (mem_comp.mp h2).symm)

end
end Bethe.Graph
