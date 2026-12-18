module
public import Cycles.Locality
public import Cycles.Line

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


/-- Number the vertices of a locally finite simple graph by natural numbers.
Only the root component will be observed. Unused addresses can be isolated. -/
structure Indexed where
  nb : ℕ → Finset ℕ
  sym : ∀ {i j}, j ∈ nb i → i ∈ nb j
  irr : ∀ i, i ∉ nb i

namespace Indexed
variable (G : Indexed)

def adj (x y : ℕ) := y ∈ G.nb x
theorem symm (x y : ℕ) : G.adj x y → G.adj y x := G.sym

/-- All vertices within the stated distance, including the center. -/
def disk (v : ℕ) : ℕ → Finset ℕ
  | 0 => {v}
  | r+1 => insert v ((disk v r).biUnion G.nb)

abbrev Link := ℕ × ℕ
def valid (e : Link) := e.1 < e.2 ∧ G.adj e.1 e.2

def edges (v r : ℕ) :=
  ((G.disk v r) ×ˢ (G.disk v r)).filter G.valid

variable {G} {a b c d i j k l r s v w x y : ℕ} {e : Link}

@[simp] theorem mem_disk : x ∈ G.disk v r ↔ Near G.adj v r x := by
  induction r generalizing x with
  | zero =>
    simp only [disk,mem_singleton]
    exact ⟨fun h => h ▸ .self _,fun h => h.zero.symm⟩
  | succ n ih =>
    rw [disk,mem_insert,mem_biUnion]
    refine ⟨?_,?_⟩
    · rintro (rfl|⟨u,h,hx⟩)
      · exact .self _
      · exact (ih.mp h).hop hx
    · intro h
      cases h with
      | self => exact Or.inl rfl
      | hop h hx => exact Or.inr ⟨_,ih.mpr h,hx⟩

@[simp] theorem mem_edges : e ∈ G.edges v r ↔
    (Near G.adj v r e.1 ∧ Near G.adj v r e.2) ∧ G.valid e := by
  simp [edges]

variable (G)

abbrev cut (v r : ℕ) : Graph where
  V := ↥(G.disk v r)
  E := ↥(G.edges v r)
  nv := ⟨⟨v,mem_disk.mpr (.self _)⟩⟩
  left i := ⟨i.val.1,mem_disk.mpr (mem_edges.mp i.property).1.1⟩
  right i := ⟨i.val.2,mem_disk.mpr (mem_edges.mp i.property).1.2⟩
  loopless i he := (mem_edges.mp i.property).2.1.ne (congrArg Subtype.val he)
  simple i j h := by
    rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val hl) (congrArg Subtype.val hr))
    · have h1 : i.val.1 = j.val.2 := congrArg Subtype.val hl
      have h2 : i.val.2 = j.val.1 := congrArg Subtype.val hr
      have hh := (mem_edges.mp i.property).2.1
      rw [h1,h2] at hh
      exact False.elim ((mem_edges.mp j.property).2.1.not_ge hh.le)

def center (v r : ℕ) : (G.cut v r).V := ⟨v,mem_disk.mpr (.self _)⟩
def view (v r : ℕ) : Graph.Root := ⟨G.cut v r,G.center v r⟩

variable {G}

theorem incident {t : (G.cut v r).E} {u : (G.cut v r).V} :
    (G.cut v r).hasEnd t u ↔ t.val.1 = u.val ∨ t.val.2 = u.val :=
  or_congr Subtype.ext_iff Subtype.ext_iff

theorem has_link {u y : (G.cut v r).V} (h : G.adj u.val y.val) :
    (G.cut v r).adjacent u y := by
  have hn : u ≠ y := by rintro rfl; exact G.irr _ h
  refine ⟨hn,?_⟩
  rcases lt_or_gt_of_ne (show u.val ≠ y.val from fun he => hn (Subtype.ext he)) with hl|hl
  · have hm : (u.val,y.val) ∈ G.edges v r :=
      mem_edges.mpr ⟨⟨mem_disk.mp u.property,mem_disk.mp y.property⟩,hl,h⟩
    exact ⟨⟨_,hm⟩,incident.mpr (.inl rfl),incident.mpr (.inr rfl)⟩
  · have hm : (y.val,u.val) ∈ G.edges v r :=
      mem_edges.mpr ⟨⟨mem_disk.mp y.property,mem_disk.mp u.property⟩,hl,G.sym h⟩
    exact ⟨⟨_,hm⟩,incident.mpr (.inr rfl),incident.mpr (.inl rfl)⟩

theorem adj_iff {u z : (G.cut v r).V} :
    (G.cut v r).adjacent u z ↔ G.adj u.val z.val := by
  refine ⟨?_,has_link⟩
  rintro ⟨hn,t,ht,hz⟩
  have ha := (mem_edges.mp t.property).2.2
  rcases incident.mp ht with h|h <;> rcases incident.mp hz with k|k
  · exact (hn (Subtype.ext (h.symm.trans k))).elim
  · rw [← h,← k]; exact ha
  · rw [← h,← k]; exact G.sym ha
  · exact (hn (Subtype.ext (h.symm.trans k))).elim

theorem to_raw {u z : (G.cut v r).V} (h : Near (G.cut v r).adjacent u k z) :
    Near G.adj u.val k z.val := h.map (f := Subtype.val) (fun _ _ => adj_iff.mp)

theorem from_raw {u z : (G.cut v r).V} (h : Near G.adj u.val k z.val)
    (hu : Near G.adj v l u.val) (hr : l+k ≤ r) : Near (G.cut v r).adjacent u k z := by
  generalize he : z.val = x at h
  induction h generalizing z with
  | self => obtain rfl := Subtype.ext he; exact .self _
  | @hop n a b hh ha ih =>
    have hm : a ∈ G.disk v r := mem_disk.mpr ((hu.trans hh).mono (by omega))
    exact (ih (z := ⟨_,hm⟩) (by omega) rfl).hop (adj_iff.mpr (by rw [he]; exact ha))

end Indexed
end
end Cycles
