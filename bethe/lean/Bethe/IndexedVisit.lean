module
public import Bethe.IndexedCoupling

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}

variable {u : Tape} {w : Labels.Ω} {hc : 0 < c} {L : Law c W}


variable (h : Linked L a z i u w) (hc : 0 < c)
theorem bare_visit (L : Law c W) (s : State c W) (l : List ℕ) :
    L.bare.visits s l ↔ L.tree.visits s l := by
  induction l generalizing s with
  | nil => exact Iff.rfl
  | cons j l ih =>
    erw [L.bare.visit_cons,L.tree.visit_cons,ih]

theorem bare_arrival (L : Law c W) (s : State c W) (l : List ℕ) :
    L.bare.arrival s l = L.tree.arrival s l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact ih _

include h


theorem Linked.visits (hl : Reduced a.near i none l) :
    (L.bare.bonds hc).visits (a.seen z i,w) (a.encode z i l) ↔ pass a u i l := by
  induction l using List.reverseRecOn with
  | nil => exact Iff.rfl
  | append_singleton m j ih =>
    obtain ⟨hm,hj⟩ := prepare hl
    have hg : L.bare.visits (a.seen z i) (a.encode z i (m++[j])) :=
      (bare_visit L _ _).mpr (L.visit_encode z hl)
    have hh := h.last hl
    rw [last_step] at hg hh ⊢
    erw [Tree.percolation_edge (T:=L.bare) hc (x:=(a.seen z i,w)) hg]
    dsimp only
    rw [hh,ih hm,pass_last]
    have he : L.bare.arrival (a.seen z i) (a.encode z i m) = a.seen z (m.getLastD i) :=
      (bare_arrival L _ _).trans ((L.arrival _ _ _ _).trans (congrArg (a.seen z) (walk_encode z hm)))
    erw [he]
    have hw : L.bare.w (a.seen z (m.getLastD i)) (a.rank z (m.getLastD i) j) =
        a.w (m.getLastD i) j := weight_rank _ hj
    erw [hw]
    rfl

theorem Linked.path (hl : Reduced (trim a u).near i none l) :
    (L.bare.bonds hc).visits (a.seen z i,w) (a.encode z i l) :=
  (h.visits hc (reduced.mp hl).1).mpr (reduced.mp hl).2

theorem Linked.decode (hl : (L.bare.bonds hc).visits (a.seen z i,w) l) :
    ∃ m, Reduced (trim a u).near i none m ∧ l = a.encode z i m := by
  have he : L.tree.visits (a.seen z i) l :=
    (bare_visit L _ _).mp ((L.bare.percolate hc).initial (a.seen z i,w) hl)
  obtain ⟨m,hm,rfl⟩ := L.visit_decode he
  exact ⟨_,reduced.mpr ⟨hm,(h.visits hc hm).mp hl⟩,rfl⟩

omit h in
theorem injective_walk (L : Law c W) (hc : 0 < c)
    (hl : (L.bare.bonds hc).visits (a.seen z i,w) l)
    (hm : (L.bare.bonds hc).visits (a.seen z i,w) m) (he : a.walk z i l = a.walk z i m) : l = m :=
  have t : L.tree.visits (a.seen z i) l := (bare_visit L _ _).mp ((L.bare.percolate hc).initial _ hl)
  have s : L.tree.visits (a.seen z i) m := (bare_visit L _ _).mp ((L.bare.percolate hc).initial _ hm)
  congrArg Subtype.val ((L.component a z i).injective (a₁:=⟨l,t⟩) (a₂:=⟨m,s⟩) (Subtype.ext he))

def Linked.vertices :
    (L.bare.bonds hc).Vertex (a.seen z i,w) ≃ {j // (trim a u).Reach i j} := by
  have hr (v : (L.bare.bonds hc).Vertex (a.seen z i,w)) :
      (trim a u).Reach i (a.walk z i v.val) := by
    obtain ⟨m,hm,he⟩ := h.decode hc v.property
    rw [he,walk_encode z (reduced.mp hm).1]
    exact path_reach hm
  refine Equiv.ofBijective (fun v => ⟨_,hr v⟩) ⟨?_,?_⟩
  · intro l t h'
    exact Subtype.ext (injective_walk L hc l.property t.property (congrArg Subtype.val h'))
  intro j
  obtain ⟨m,hm,he⟩ := reach_path j.property
  exact ⟨⟨a.encode z i m,h.path hc hm⟩,Subtype.ext ((walk_encode z (reduced.mp hm).1).trans he)⟩

theorem Linked.infinite :
    (L.bare.bonds hc).size (a.seen z i,w) = ∞ ↔ Infinite {j // (trim a u).Reach i j} :=
  ((L.bare.bonds hc).infinite_vertices_iff _).trans (h.vertices hc).infinite_iff

end
end Bethe.Net.Bond
