module
public import Cycles.Layers
public import Cycles.Frequencies
public import Cycles.Tables

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable (G : Graph)
/-- Adjacency for the usual vertex-rooted Benjamini--Schramm topology. -/
def adjacent (v w : G.V) := v ≠ w ∧ ∃ e, G.hasEnd e v ∧ G.hasEnd e w

def opposite (v : G.V) (e : G.E) := if G.left e = v then G.right e else G.left e

theorem nbhd_bound {d : ℕ} (hd : G.bounded d) (v : G.V) :
    (univ.filter (G.adjacent v)).card ≤ d := by
  refine (card_le_card (t := (G.star v).image (G.opposite v)) ?_).trans (card_image_le.trans (hd _))
  intro w hw
  obtain ⟨_,hne,e,hv,hw'⟩ := mem_filter.mp hw
  refine mem_image.mpr ⟨e,star_iff.mpr hv,?_⟩
  rcases hv with rfl|rfl <;> rcases hw' with rfl|rfl
  · exact (hne rfl).elim
  · simp [opposite]
  · simp [opposite,G.loopless e]
  · exact (hne rfl).elim

structure Root where
  graph : Graph
  root : graph.V

def sample : RootSample Root where
  I := G.V
  law := Dist.uniform _
  atRoot := fun v => ⟨G,v⟩

def same (r : ℕ) (a b : Root) :=
  ∃ R, Isometry a.graph.adjacent b.graph.adjacent a.root b.root r R

def balls : Balls Root where
  iso r :=
    { r := same r
      iseqv := ⟨fun a => ⟨_,Isometry.refl ..⟩,
        fun h => by obtain ⟨_,h⟩ := h; exact ⟨_,h.symm⟩,
        fun h h' => by obtain ⟨_,h⟩ := h; obtain ⟨_,h'⟩ := h'; exact ⟨_,h.trans h'⟩⟩ }

abbrev Law := balls.Law

def Locally (G : ℕ → Graph) (μ : Law) :=
  balls.Converges (fun j => (G j).sample) μ

def Sofic (G : ℕ → Graph) (μ : Law) := Locally G μ ∧ ∃ d, ∀ j, (G j).bounded d

theorem finite_types {Gs : ℕ → Graph} {d : ℕ} (hd : ∀ j, (Gs j).bounded d) :
    balls.FiniteTypes (fun j => (Gs j).sample) := by
  intro r
  let k := (d+1)^r
  let c (j : ℕ) (v : (Gs j).V) : Table k Bool :=
    Table.code (mem_region.mpr (.self _))
      (region_size _ v ((Gs j).nbhd_bound (hd j)) r) (fun a b => decide ((Gs j).adjacent a b))
  refine Balls.codes (G := fun j => (Gs j).sample) c ?_
  intro j v l w he
  obtain ⟨R,hR,hw,he'⟩ := Table.decode _ _ _ he
  change ∃ R, Isometry (Gs j).adjacent (Gs l).adjacent v w r R
  exact ⟨R,hR,hw,fun h h' => by simpa using he' h h'⟩

/-- No restriction on the limiting law is needed to take the pointwise limit
when the ball frequencies themselves converge. -/
theorem of_frequencies {Gs : ℕ → Graph}
    (h : ∀ r t, ∃ a, Tendsto (fun j => balls.freq (Gs j).sample r t) atTop (𝓝 a)) :
    ∃ μ, Locally Gs μ := by
  choose μ hμ using h
  exact ⟨μ,hμ⟩

variable {G} {H J : Graph} {v u : G.V} {w z : H.V} {e : G.E} {f : H.E}
    {r : ℕ} {R : G.V → H.V → Prop}

theorem adjacent_of_ends (hv : G.hasEnd e v) (hu : G.hasEnd e u) :
    v = u ∨ G.adjacent v u :=
  (eq_or_ne v u).imp id (fun h => ⟨h,e,hv,hu⟩)

theorem ends_unique (hu : G.hasEnd e v) (hv : G.hasEnd e u) (hne : v ≠ u) :
    G.left e = v ∧ G.right e = u ∨ G.left e = u ∧ G.right e = v := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all

theorem ends_determine (hu : G.hasEnd e v) (hv : G.hasEnd e u) {f : G.E}
    (hu' : G.hasEnd f v) (hv' : G.hasEnd f u) (hne : v ≠ u) : e = f := by
  apply G.simple
  rcases ends_unique hu hv hne with h|h <;>
    rcases ends_unique hu' hv' hne with h'|h' <;> grind

/-- Lift a vertex matching to pairs of edges, with either endpoint ordering. -/
def pairs (G H : Graph) (R : G.V → H.V → Prop) (e : G.E) (f : H.E) :=
  R (G.left e) (H.left f) ∧ R (G.right e) (H.right f) ∨
  R (G.left e) (H.right f) ∧ R (G.right e) (H.left f)

theorem pairs.flip (h : G.pairs H R e f) : H.pairs G (flip R) f e := by
  unfold pairs at *
  simp only [Function.flip_def]
  tauto

theorem pairs_at {S T} (m : Match S T R) (p : G.pairs H R e f) (h : R v w) :
    G.hasEnd e v ↔ H.hasEnd f w := by
  unfold hasEnd
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact or_congr ⟨fun he => m.uniq (he ▸ a) h,fun he => m.inj (he ▸ a) h⟩
      ⟨fun he => m.uniq (he ▸ b) h,fun he => m.inj (he ▸ b) h⟩
  · conv => rhs; rw [or_comm]
    exact or_congr ⟨fun he => m.uniq (he ▸ a) h,fun he => m.inj (he ▸ a) h⟩
      ⟨fun he => m.uniq (he ▸ b) h,fun he => m.inj (he ▸ b) h⟩

theorem pairs_unique {S T} (m : Match S T R) (a : G.pairs H R e f) {g : H.E}
    (b : G.pairs H R e g) : f = g := by
  have he (z : H.V) (h : H.hasEnd f z) : H.hasEnd g z := by
    obtain ⟨v,hv⟩ := m.rev z (by
      rcases h with rfl|rfl <;> rcases a with ⟨a,b⟩|⟨a,b⟩ <;>
        first | exact m.tgt a | exact m.tgt b)
    exact (pairs_at m b hv).mp ((pairs_at m a hv).mpr h)
  exact ends_determine (hasEnd.left f) (hasEnd.right f)
    (he _ (hasEnd.left f)) (he _ (hasEnd.right f)) (H.loopless _)

theorem pair_exists (h : Isometry G.adjacent H.adjacent v w r R)
    (h1 : Near G.adjacent v r (G.left e)) (h2 : Near G.adjacent v r (G.right e)) :
    ∃ f, G.pairs H R e f := by
  obtain ⟨b,hb⟩ := h.matched.fwd _ (mem_region.mpr h1)
  obtain ⟨c,hc⟩ := h.matched.fwd _ (mem_region.mpr h2)
  obtain ⟨hne,f,hf,hf'⟩ := (h.moves hb hc).mp
    ⟨G.loopless _,e,hasEnd.left _,hasEnd.right _⟩
  refine ⟨f,?_⟩
  rcases ends_unique hf hf' hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨hb,hc⟩
  · exact Or.inr ⟨hb,hc⟩

end
end Cycles.Graph
