module
public import Bethe.Cover

@[expose] public section
namespace Bethe.Graph.Span
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {m : ℕ} {σ : G.Sheets m}
  {F : Finset G.E} {g : G.V → Equiv.Perm (Fin m)}

/-- A fibre numbering that trivializes precisely the edges required of it. -/
def Aligned (σ : G.Sheets m) (F : Finset G.E) (g : G.V → Equiv.Perm (Fin m)) :=
  ∀ e ∈ F, ∀ i, σ e (g (G.left e) i) = g (G.right e) i

theorem Aligned.extend (h : Aligned σ F g) {a : G.E}
    (ha : ¬ G.conn F (G.left a) (G.right a)) :
    ∃ g', Aligned σ (insert a F) g' := by
  let τ := ((g (G.left a)).trans (σ a)).trans (g (G.right a)).symm
  let S := G.conn F (G.right a)
  refine ⟨fun v => if S v then τ.trans (g v) else g v,?_⟩
  intro e he i
  dsimp only
  rcases mem_insert.mp he with rfl|he
  · have hl : ¬ S (G.left e) := fun h' => ha h'.symm
    have hr : S (G.right e) := conn.refl _
    rw [ite_eq_right hl,ite_eq_left hr]
    simp [τ]
  have hx : S (G.left e) ↔ S (G.right e) :=
    ⟨fun p => p.trans (.edge he), fun p => p.trans (conn.edge he).symm⟩
  by_cases k : S (G.left e)
  · rw [ite_eq_left k,ite_eq_left (hx.mp k)]
    exact h e he (τ i)
  rw [ite_eq_right k,ite_eq_right (mt hx.mpr k)]
  exact h e he i

/-- Descending Kruskal order. One and the same labelling works for every
threshold, and every edge is spanned by edges of at least its count. -/
theorem spanning (σ : G.Sheets m) (cnt : G.E → ℕ) (s : Finset G.E) :
    ∃ (F : Finset G.E) (g : G.V → Equiv.Perm (Fin m)), F ⊆ s ∧ Aligned σ F g ∧
      ∀ e ∈ s, G.conn (F.filter fun f => cnt e ≤ cnt f) (G.left e) (G.right e) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,fun _ => Equiv.refl _,Subset.refl _,by simp [Aligned],by simp⟩
    obtain ⟨a,ha,hmin⟩ := exists_min_image s cnt hs
    obtain ⟨F,g,hF,hg,hconn⟩ := ih (s.erase a) (erase_ssubset ha)
    have hsub := hF.trans (erase_subset a s)
    by_cases h : G.conn F (G.left a) (G.right a)
    · refine ⟨F,g,hsub,hg,fun e he => ?_⟩
      by_cases k : e = a
      · subst e
        exact h.mono (fun f hf => mem_filter.mpr ⟨hf,hmin _ (hsub hf)⟩)
      exact hconn e (mem_erase.mpr ⟨k,he⟩)
    obtain ⟨g',hg'⟩ := hg.extend h
    refine ⟨insert a F,g',insert_subset ha hsub,hg',fun e he => ?_⟩
    by_cases k : e = a
    · subst e
      exact conn.edge (mem_filter.mpr ⟨mem_insert_self _ _,le_rfl⟩)
    exact (hconn e (mem_erase.mpr ⟨k,he⟩)).mono (filter_subset_filter _ (subset_insert _ _))

theorem comps_threshold {cnt : G.E → ℕ}
    (h : ∀ e, G.conn (F.filter fun f => cnt e ≤ cnt f) (G.left e) (G.right e))
    (i : ℕ) :
    G.comps (F.filter (fun f => i < cnt f)) =
      G.comps (univ.filter (fun f => i < cnt f)) := by
  let T := F.filter fun f => i < cnt f
  unfold comps
  congr 1
  funext v
  ext u
  rw [mem_comp,mem_comp]
  refine ⟨fun p => p.mono (filter_subset_filter _ (subset_univ _)),fun p => ?_⟩
  apply (p.closed (S:=G.conn T v) ?_).mp (conn.refl _)
  intro e he
  have hp : G.conn T (G.left e) (G.right e) := (h e).mono (by
    intro f hf
    obtain ⟨hf,hle⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hf,lt_of_lt_of_le (mem_filter.mp he).2 hle⟩)
  exact ⟨fun x => x.trans hp,fun x => x.trans hp.symm⟩

end
end Bethe.Graph.Span
