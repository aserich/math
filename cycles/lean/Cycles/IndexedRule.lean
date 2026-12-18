module
public import Cycles.IndexedPolicy

@[expose] public section
namespace Cycles.Indexed
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {G : Indexed} {a b c d i j k l r s v w x y : ℕ} {e : Link}

def touch (e : Link) (i : ℕ) := e.1 = i ∨ e.2 = i

theorem reach_both (h : G.valid e) (hi : touch e i) (hx : Near G.adj v k i) :
    Near G.adj v (k+1) e.1 ∧ Near G.adj v (k+1) e.2 := by
  rcases hi with rfl|rfl
  · exact ⟨hx.mono (Nat.le_succ _),hx.hop h.2⟩
  · exact ⟨hx.hop (G.sym h.2),hx.mono (Nat.le_succ _)⟩

theorem reach_edge (h : G.valid e) (hi : touch e i) (hx : Near G.adj v k i)
    (hr : k+1 ≤ r) : e ∈ G.edges v r :=
  mem_edges.mpr ⟨⟨(reach_both h hi hx).1.mono hr,(reach_both h hi hx).2.mono hr⟩,h⟩

def window (s : ℕ) (h : G.valid e) : (G.cut e.1 (2*s+2)).E :=
  ⟨e,reach_edge h (Or.inl rfl) (.self 0) (by omega)⟩

variable (G) (p : EdgeRule s) (z : Sample Link)

/-- Read a radius-s rule on a finite representative of the rooted edge ball. -/
def probability (e : Link) : ℝ :=
  if h : G.valid e then
    (p.use (G.cut e.1 (2*s+2)).net).prob (G.restrict e.1 (2*s+2) z) (window s h)
  else 0

def selected := {e : Link | G.valid e ∧ z.2 e ≤ G.probability p z e}

def step (i j : ℕ) := ∃ e ∈ G.selected p z, touch e i ∧ touch e j

/-- All vertices reachable from v through selected edges, via a finite
path of any length. This includes v even for an isolated root. -/
def component (v : ℕ) := {u | ∃ n, Near (G.step p z) v n u}

def star (v : ℕ) := (G.edges v 1).filter (fun e => touch e v)

def edgeTerm (w : ℝ) (e : Link) :=
  binaryEntropy (G.probability p z e) + G.probability p z e * log w

variable {G}

@[simp] theorem star_iff : e ∈ G.star v ↔ G.valid e ∧ touch e v := by
  rw [star,mem_filter]
  exact ⟨fun h => ⟨(mem_edges.mp h.1).2,h.2⟩,fun h => ⟨reach_edge h.1 h.2 (.self 0) le_rfl,h.2⟩⟩

theorem probability_meas (G : Indexed) (e : Link) :
    Measurable (fun z => G.probability p z e) := by
  by_cases h : G.valid e
  · simp only [probability,dite_eq_left h]
    exact ((p.use _).meas_prob _).comp (restrict_law ..).measurable
  · simp only [probability,dite_eq_right h]; exact measurable_const

theorem read (t : (G.cut v r).E) (hx : Near G.adj v l t.val.1)
    (hr : l + (2*s+2) ≤ r) :
    G.probability p z t.val = (p.use (G.cut v r).net).prob (G.restrict v r z) t := by
  rw [probability,dite_eq_left (mem_edges.mp t.property).2]
  let a := (G.cut v r).left t
  exact agree (G:=G) (a:=t.val.1) (i:=2*s+2) (b:=v) (j:=r)
    z (u:=G.center t.val.1 (2*s+2)) (t:=a) (.self 0) hx rfl (by omega) hr p rfl rfl

theorem chosen_iff (t : (G.cut v r).E) (hx : Near G.adj v l t.val.1)
    (hr : l + (2*s+2) ≤ r) :
    t ∈ (p.use (G.cut v r).net).chosen (G.restrict v r z) ↔ t.val ∈ G.selected p z := by
  rw [Policy.chosen_eq,mem_filter, and_iff_right (mem_univ t)]
  change z.2 t.val ≤ _ ↔ G.valid t.val ∧ z.2 t.val ≤ G.probability p z t.val
  rw [and_iff_right (mem_edges.mp t.property).2,read p z t hx hr]

theorem star_sum (w : ℝ) (v r : ℕ) (G : Indexed) (hr : 1 + (2*s+2) ≤ r) :
    (∑ e ∈ G.star v, G.edgeTerm p z w e) =
      ∑ e ∈ (G.cut v r).star (G.center v r),
        (p.use (G.cut v r).net).edgeTerm w (G.restrict v r z) e := by
  symm
  refine sum_bij (fun t _ => t.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
  · intro t ht
    exact star_iff.mpr ⟨(mem_edges.mp t.property).2,incident.mp (Graph.star_iff.mp ht)⟩
  · intro e he
    obtain ⟨h,hh⟩ := star_iff.mp he
    exact ⟨⟨e,reach_edge h hh (.self 0) (by omega)⟩,Graph.star_iff.mpr (incident.mpr hh),rfl⟩
  · intro t ht
    have hh : touch t.val v := incident.mp (Graph.star_iff.mp ht)
    have hx := (reach_both (mem_edges.mp t.property).2 hh (.self 0)).1
    rw [Policy.edgeTerm,edgeTerm,read p z t hx hr]

end
end Cycles.Indexed
