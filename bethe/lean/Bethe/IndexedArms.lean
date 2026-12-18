module
public import Bethe.IndexedVisit

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}


/-- Vertices of the component lying beyond the neighbor j, with
no return to i. This definition uses actual nonbacktracking paths. -/
def Through (a : Net c W) (i j k : ℕ) :=
  ∃ l, Reduced a.near i none (j::l) ∧ (j::l).getLastD i = k

def arms (a : Net c W) (i : ℕ) :=
  (a.near i).filter (fun j => Infinite {k // Through a i j k})

def count (a : Net c W) (i : ℕ) := (arms a i).card
def over (a : Net c W) (i : ℕ) := max ((count a i:ℝ)-2) 0

variable {u : Tape} {w : Labels.Ω} {hc : 0 < c} {L : Law c W}


variable (h : Linked L a z i u w) (hc : 0 < c)
include h


theorem Linked.port (hj : j ∈ a.near i) :
    a.rank z i j ∈ (L.bare.bonds hc).ports (a.seen z i,w) ↔ j ∈ (trim a u).near i := by
  have hh := h.visits hc (l:=[j]) ⟨hj,nofun,trivial⟩
  rw [adj,and_iff_right hj]
  change ((L.bare.bonds hc).visits _ [a.rank z i j] ↔ Live a u i j ∧ True) at hh
  simp only [Tree.visits,Tree.walks,and_true] at hh
  exact hh

theorem Linked.decode_arm (hj : j ∈ a.near i)
    (hl : (L.bare.bonds hc).visits (a.seen z i,w) (a.rank z i j::l)) :
    ∃ m, Reduced (trim a u).near i none (j::m) ∧ l = a.encode z j m := by
  obtain ⟨m,hm,he⟩ := h.decode hc hl
  cases m with
  | nil => contradiction
  | cons k m =>
    rw [encode,List.cons.injEq] at he
    have := a.rank_inj z i hj (adj.mp (show k ∈ (trim a u).near i from hm.1)).1 he.1
    subst k
    exact ⟨m,hm,he.2⟩

def Linked.branch (hj : j ∈ a.near i) :
    (L.bare.bonds hc).Beyond (a.seen z i,w) (a.rank z i j) ≃
      {k // Through (trim a u) i j k} := by
  let V := (L.bare.bonds hc).Beyond (a.seen z i,w) (a.rank z i j)
  have he (v : V) : Through (trim a u) i j (a.walk z i (a.rank z i j :: v.val)) := by
    obtain ⟨m,hm,ht⟩ := h.decode_arm hc hj v.property
    rw [ht,← encode,walk_encode z (reduced.mp hm).1]
    exact ⟨m,hm,rfl⟩
  refine Equiv.ofBijective (fun v => ⟨_,he v⟩) ⟨?_,?_⟩
  · intro l t h'
    have hh := injective_walk L hc l.property t.property (congrArg Subtype.val h')
    exact Subtype.ext (List.cons.inj hh).2
  rintro ⟨k,m,hm,rfl⟩
  exact ⟨⟨a.encode z j m,h.path hc hm⟩,Subtype.ext (walk_encode z (reduced.mp hm).1)⟩

theorem Linked.rays :
    (L.bare.bonds hc).rays (a.seen z i,w) = (arms (trim a u) i).image (a.rank z i) := by
  ext p
  erw [(L.bare.bonds hc).through_infinite,mem_image]
  constructor
  · rintro ⟨hp,hh⟩
    have hv : p ∈ a.ports z i := ((L.bare.percolate hc).mem.mp hp).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact ⟨j,mem_filter.mpr ⟨(h.port hc hj).mp hp,
      (h.branch hc hj).infinite_iff.mp hh⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hu,hh⟩ := mem_filter.mp hj
  have hv := (adj.mp hu).1
  exact ⟨(h.port hc hv).mpr hu,(h.branch hc hv).infinite_iff.mpr hh⟩

theorem Linked.surplus :
    (L.bare.bonds hc).surplus (a.seen z i,w) = over (trim a u) i := by
  have hj : Set.InjOn (a.rank z i) ↑(arms (trim a u) i) :=
    (a.rank_inj z i).mono fun _ ht => (adj.mp (mem_filter.mp ht).1).1
  change max ((((L.bare.bonds hc).rays (a.seen z i,w)).card:ℝ)-2) 0 = _
  rw [h.rays hc,card_image_of_injOn hj]
  rfl

end
end Bethe.Net.Bond
