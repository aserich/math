module
public import Bethe.PairView

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


open OrderBall
variable (h : Linked L a z i u w) (R : Rule r)

include h

theorem Linked.chosen (hj : j ∈ a.near i) :
    a.rank z i j ∈ (R.run L.tree).opened.ports (a.seen z i,w) ↔ Direct.kept R a u i j := by
  erw [Tree.Decision.mem,and_iff_right (show a.rank z i j ∈ L.tree.ports (a.seen z i) from Net.port z hj)]
  unfold Tree.Decision.kept Direct.kept
  change (w [token L a z i j]).2 ≤ (R.run L.tree).p (a.seen z i,w) (a.rank z i j) ↔ _
  rw [h.read hj,h.probability R hj]

theorem Linked.kept_path (hl : Reduced a.near i none l) :
    (R.run L.tree).opened.visits (a.seen z i,w) (a.encode z i l) ↔ Direct.pass R a u i l := by
  induction l generalizing i w with
  | nil => exact Iff.rfl
  | cons j l ih =>
    rw [Reduced,reduced_iff] at hl
    have hm : (R.run L.tree).opened.move (a.seen z i,w) (a.rank z i j) =
        (a.seen z j,Address.shift (token L a z i j) w) := forward_port L z w hl.1
    have hb : (R.run L.tree).opened.back (a.seen z i,w) (a.rank z i j) =
        a.rank z j i := backward_port L z w hl.1
    have ha := (avoids_encode z hl.2.2.1 (a.sym _ _ hl.1)).mpr hl.2.2.2
    rw [encode,Direct.pass]
    erw [Tree.visit_cons,hm,hb,h.chosen R hl.1,and_iff_left ha,ih (h.shift hl.1) hl.2.2.1]

theorem Linked.open_decode (hl : (R.run L.tree).opened.visits (a.seen z i,w) l) :
    ∃ m, Reduced (Direct.openGraph R a u).near i none m ∧ l = a.encode z i m := by
  obtain ⟨m,hm,rfl⟩ := L.visit_decode (a:=a) (i:=i) (z:=z)
    ((R.run L.tree).initial (a.seen z i,w) hl)
  exact ⟨m,(Direct.reduced R).mpr ⟨hm,(h.kept_path R hm).mp hl⟩,rfl⟩

/-- All the vertices of the sampled open component, counted once each. -/
def Linked.cluster :
    (R.run L.tree).opened.Vertex (a.seen z i,w) ≃ {j // (Direct.openGraph R a u).Reach i j} := by
  have hr (v : (R.run L.tree).opened.Vertex (a.seen z i,w)) :
      (Direct.openGraph R a u).Reach i (a.walk z i v.val) := by
    obtain ⟨t,ht,he⟩ := h.open_decode R v.property
    rw [he,walk_encode z ((Direct.reduced R).mp ht).1]
    exact path_reach ht
  refine Equiv.ofBijective (fun v => ⟨_,hr v⟩) ⟨?_,?_⟩
  · intro l t h'
    have h₁ := (R.run L.tree).initial (a.seen z i,w) l.property
    have h₂ := (R.run L.tree).initial (a.seen z i,w) t.property
    have he : a.walk z i l.val = a.walk z i t.val := congrArg Subtype.val h'
    exact Subtype.ext (congrArg (fun q : L.tree.Vertex (a.seen z i) => q.val)
      ((L.component a z i).injective (a₁:=⟨l.val,h₁⟩) (a₂:=⟨t.val,h₂⟩)
        (Subtype.ext he)))
  intro j
  obtain ⟨m,hm,he⟩ := reach_path j.property
  obtain ⟨hl,hh⟩ := (Direct.reduced R).mp hm
  exact ⟨⟨a.encode z i m,(h.kept_path R hl).mpr hh⟩,Subtype.ext ((walk_encode z hl).trans he)⟩

theorem Linked.b_at (t : (R.run L.tree).opened.Vertex (a.seen z i,w)) :
    (R.run L.tree).opened.b ((R.run L.tree).opened.arrival (a.seen z i,w) t.val) =
      a.b (h.cluster R t).val := by
  rw [((R.run L.tree).walk_end _ _).1]
  change State.field (L.tree.seeds.arrival (a.seen z i,w) t.val).1 = _
  erw [L.tree.seeds_fst,L.arrival a z i]
  rfl

end
end Bethe.Net.Bond
