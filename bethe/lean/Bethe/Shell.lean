module
public import Bethe.Force

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}

/-- Edges with at least one endpoint within r steps of v. -/
def shell (v : G.V) (r : ℕ) :=
  univ.filter fun e => ∃ u, G.touch e u ∧ G.close v r u

theorem mem_shell : e ∈ shell v r ↔ ∃ u, G.touch e u ∧ G.close v r u := by simp [shell]
theorem left_shell (e : G.E) (r : ℕ) : e ∈ shell (G.left e) r :=
  mem_shell.mpr ⟨_,Or.inl rfl,.self _⟩
theorem member_shell (h : e ∈ shell v r) (hs : r ≤ s) : e ∈ shell v s := by
  obtain ⟨u,he,hu⟩ := mem_shell.mp h
  exact mem_shell.mpr ⟨u,he,hu.mono hs⟩

def level (v : G.V) (e : G.E) := if h : ∃ l, e ∈ shell v l then Nat.find h else 0

theorem level_le (he : e ∈ shell v r) : level v e ≤ r := by
  unfold level
  rw [dite_eq_left (show ∃ l, e ∈ shell v l from ⟨_,he⟩)]
  exact Nat.find_min' _ he

theorem level_close (he : e ∈ shell v r) (hu : G.touch e u) : G.close v (level v e+1) u := by
  have h0 : e ∈ shell v (level v e) := by
    unfold level
    rw [dite_eq_left (show ∃ l, e ∈ shell v l from ⟨_,he⟩)]
    exact Nat.find_spec (show ∃ l, e ∈ shell v l from ⟨_,he⟩)
  obtain ⟨z,hz,hh⟩ := mem_shell.mp h0
  exact hh.trans (close_inc e hz hu)

/-- A component touching an exterior edge must reach the shell boundary. -/
theorem shell_small (he : e ∈ shell v r) (hu : G.touch e u)
    (hs : (G.comp A u).card ≤ r-level v e) (hB : Disjoint B (shell v r)) :
    G.comp (B ∪ A) u = G.comp A u := by
  have hn (i : G.V) (hi : i ∈ G.comp A u) : G.close v r i := by
    have h1 := level_close he hu
    have hp := comp_pos A u
    have h2 := (component_size A u).2 hi
    exact (h1.trans (mem_ball.mp h2)).mono (by omega)
  apply Subset.antisymm _ (comp_mono u subset_union_right)
  intro i hi
  apply ((mem_comp.mp hi).closed (S:=fun z => z ∈ G.comp A u) ?_).mp (mem_comp.mpr (.refl _))
  intro f hf
  rcases mem_union.mp hf with hf|hf
  · have h := disjoint_left.mp hB hf
    exact ⟨fun hl => (h (mem_shell.mpr ⟨_,Or.inl rfl,hn _ hl⟩)).elim,
      fun hr => (h (mem_shell.mpr ⟨_,Or.inr rfl,hn _ hr⟩)).elim⟩
  simp only [mem_comp]
  exact ⟨fun a => a.trans (.edge hf),fun a => a.trans (conn.edge hf).symm⟩

theorem shell_far {i : G.V} (he : e ∈ shell v r) (hi : ¬ G.close v (r+1) i)
    (hu : G.touch e u) (ha : G.conn A i u) : r-level v e < (G.comp A i).card := by
  by_contra! hh
  apply hi
  have hp := comp_pos A i
  have h2 := close_symm (mem_ball.mp ((component_size A i).2 (mem_comp.mpr ha)))
  exact ((level_close he hu).trans h2).mono (by omega)

end
end Bethe.Graph
