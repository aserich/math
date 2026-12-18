module
public import Cycles.Spins
public import Cycles.Tables
public import Cycles.Frequencies

@[expose] public section
namespace Cycles.System
noncomputable section
open Finset Filter Topology
open scoped Classical

structure Root (b : ℕ) where
  graph : System b
  root : graph.V

variable {b : ℕ}

def sample (G : System b) : RootSample (Root b) where
  I := G.V
  law := Dist.uniform _
  atRoot := fun v => ⟨G,v⟩

def same (r : ℕ) (a c : Root b) :=
  a.graph.net.Related c.graph.net r (a.graph.net.var a.root) (c.graph.net.var c.root)

def balls (b : ℕ) : Balls (Root b) where
  iso r :=
    { r := same r
      iseqv := ⟨fun _ => ⟨_,Network.Iso.refl ..⟩,
        fun h => by obtain ⟨_,h⟩ := h; exact ⟨_,h.symm⟩,
        fun h h' => by obtain ⟨_,h⟩ := h; obtain ⟨_,h'⟩ := h'; exact ⟨_,h.trans h'⟩⟩ }

abbrev Law (b : ℕ) := (balls b).Law

def Locally (G : ℕ → System b) (μ : Law b) :=
  (balls b).Converges (fun j => (G j).sample) μ

def FiniteTables (G : ℕ → System b) : Prop :=
  ∃ t : Finset (Interaction b), ∀ j a, (G j).mark a ∈ t

variable {G H : System b} {d : ℕ} {D : ℝ}

theorem Admissible.node_degree (h : G.Admissible d D) (x : G.net.Node) :
    (univ.filter (G.net.adj x)).card ≤ d := by
  cases x with
  | inl i => exact (Network.degree_V (G := G.net) i).trans (h.degree i)
  | inr a => exact (Network.degree_A (G := G.net) a).trans ((G.scope_size a).trans (h.arity a))

theorem Admissible.port_lt (h : G.Admissible d D) {x y : G.net.Node} {p : ℕ}
    (e : G.net.arc x p y) : p < d := by
  cases x <;> cases y <;> try exact False.elim e
  obtain ⟨hp,_⟩ := e
  exact hp.trans_le (h.arity _)

variable {T : Finset (Interaction b)}

def colors (h : ∀ a, G.mark a ∈ T) : G.net.Node → Option ↥T
  | .inl _ => none
  | .inr a => some ⟨_,h a⟩

theorem colors_eq (h : ∀ a, G.mark a ∈ T) (x : G.net.Node) :
    (colors (G := G) h x).map Subtype.val = G.net.color x := by
  cases x <;> rfl

abbrev Marks (T : Finset (Interaction b)) (d : ℕ) := Option ↥T × Bool × (Fin d → Bool)

def codeMark (h : ∀ a, G.mark a ∈ T) (d : ℕ) (x y : G.net.Node) : Marks T d :=
  (colors (G := G) h x, decide (G.net.adj x y), fun p => decide (G.net.arc x p.val y))

theorem iso_marks {r : ℕ} {i : G.V} {j : H.V}
    (hg : G.Admissible d D) (hh : H.Admissible d D)
    (tg : ∀ a, G.mark a ∈ T) (th : ∀ a, H.mark a ∈ T)
    {R : G.net.Node → H.net.Node → Prop}
    (m : Match (region G.net.adj (G.net.var i) r) (region H.net.adj (H.net.var j) r) R)
    (hr : R (G.net.var i) (H.net.var j))
    (he : ∀ ⦃a b a' b'⦄, R a a' → R b b' →
      codeMark (G := G) tg d a b = codeMark (G := H) th d a' b') :
    G.net.Iso H.net r (G.net.var i) (H.net.var j) R := by
  refine ⟨⟨m,hr,?_⟩,?_,?_⟩
  · intro x y x' y' a a'
    have h : decide (G.net.adj x y) = decide (H.net.adj x' y') :=
      congrArg (fun z => z.2.1) (he a a')
    simpa using h
  · intro x x' a
    rw [← colors_eq (G := G) tg,← colors_eq (G := H) th]
    exact congrArg (fun z => z.1.map Subtype.val) (he a a)
  · intro x y x' y' a a' p
    by_cases hp : p < d
    · have h : decide (G.net.arc x p y) = decide (H.net.arc x' p y') :=
        congrArg (fun z => z.2.2 ⟨p,hp⟩) (he a a')
      simpa using h
    · exact iff_of_false (fun h => hp (hg.port_lt h)) (fun h => hp (hh.port_lt h))

theorem finite_types {Gs : ℕ → System b} (h : ∀ j, (Gs j).Admissible d D)
    (ht : FiniteTables Gs) : (balls b).FiniteTypes (fun j => (Gs j).sample) := by
  obtain ⟨T,hT⟩ := ht
  intro r
  let k := (d+1)^r
  let c (j : ℕ) (v : (Gs j).V) : Table k (Marks T d) :=
    Table.code (mem_region.mpr (.self _))
      (region_size _ ((Gs j).net.var v) (h j).node_degree r) (codeMark (G := Gs j) (hT j) d)
  refine Balls.codes (G := fun j => (Gs j).sample) c ?_
  intro j v l w he
  obtain ⟨R,hR,hw,he'⟩ := Table.decode _ _ _ he
  exact ⟨R,iso_marks (h j) (h l) (hT j) (hT l) hR hw he'⟩

end
end Cycles.System
