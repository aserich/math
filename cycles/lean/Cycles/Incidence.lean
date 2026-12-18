module
public import Cycles.GraphBalls

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G H : Graph} {v : G.V} {w : H.V} {r k : ℕ} {R : G.V → H.V → Prop}
  {x z : G.net.Node} {y t : H.net.Node}

theorem no_ee (e f : G.E) : ¬ G.net.adj (G.edge e) (G.edge f) := by
  simp [Network.adj,edge,Network.var,Network.arc]

theorem no_vv (v w : G.V) : ¬ G.net.adj (G.vertex v) (G.vertex w) := by
  simp [Network.adj,vertex,Network.fac,Network.arc]

def inside (G : Graph) (v : G.V) (r : ℕ) : G.net.Node → Prop
  | .inl e => Near G.adjacent v r (G.left e) ∧ Near G.adjacent v r (G.right e)
  | .inr a => Near G.adjacent v r a

theorem net_inside (h : Near G.net.adj (G.vertex v) k x) : G.inside v k x := by
  induction h with
  | self => exact Near.self _
  | @hop k u z _hh ha ih =>
    cases u <;> cases z
    case inl.inl => exact (no_ee _ _ ha).elim
    case inr.inr => exact (no_vv _ _ ha).elim
    case inl.inr e u =>
      change Near G.adjacent v _ u
      rcases net_adj.mp ha with rfl|rfl
      · exact ih.1.mono (Nat.le_succ _)
      · exact ih.2.mono (Nat.le_succ _)
    case inr.inl u e =>
      change Near G.adjacent v k u at ih
      have he := net_adj.mp (G.net.adj_symm _ _ ha)
      have hh (z : G.V) (hz : G.hasEnd e z) : Near G.adjacent v (k+1) z := by
        rcases adjacent_of_ends he hz with rfl|a
        · exact ih.mono (Nat.le_succ _)
        · exact ih.hop a
      exact ⟨hh _ (hasEnd.left e),hh _ (hasEnd.right e)⟩

def liftRel (G H : Graph) (R : G.V → H.V → Prop) : G.net.Node → H.net.Node → Prop
  | .inl e, .inl f => G.pairs H R e f
  | .inr v, .inr w => R v w
  | _, _ => False

variable {S : Finset G.V} {T : Finset H.V}

theorem lift_flip (e : G.liftRel H R x y) : H.liftRel G (flip R) y x := by
  cases x <;> cases y
  · exact pairs.flip e
  · exact False.elim e
  · exact False.elim e
  · exact e

theorem unflip (e : H.liftRel G (flip R) y x) : G.liftRel H R x y := lift_flip e

theorem lift_uniq (m : Match S T R) (e : G.liftRel H R x y) (f : G.liftRel H R x t) : y = t := by
  cases x <;> cases y <;> cases t <;> try exact False.elim e
  all_goals try exact False.elim f
  · exact congrArg Sum.inl (pairs_unique m e f)
  · exact congrArg Sum.inr (m.uniq e f)

theorem lift_arc (m : Match S T R) (e : G.liftRel H R x y) (f : G.liftRel H R z t) (p : ℕ) :
    G.net.arc x p z ↔ H.net.arc y p t := by
  cases x <;> cases y <;> cases z <;> cases t <;> try exact False.elim e
  all_goals try exact False.elim f
  all_goals first | exact Iff.rfl | exact and_congr_right fun _ => pairs_at m e f

theorem lift_adj (m : Match S T R) (e : G.liftRel H R x y) (f : G.liftRel H R z t) :
    G.net.adj x z ↔ H.net.adj y t :=
  exists_congr fun p => or_congr (lift_arc m e f p) (lift_arc m f e p)

theorem match_fwd (h : Isometry G.adjacent H.adjacent v w r R)
    (hkr : k ≤ r) (hx : Near G.net.adj (G.vertex v) k x) : ∃ y, G.liftRel H R x y := by
  have he := net_inside (hx.mono hkr)
  cases x with
  | inl i =>
    obtain ⟨j,hj⟩ := pair_exists (e := i) h he.1 he.2
    exact ⟨H.edge j,hj⟩
  | inr a =>
    obtain ⟨b,hb⟩ := h.matched.fwd a (mem_region.mpr he)
    exact ⟨H.vertex b,hb⟩

theorem net_fwd (h : Isometry G.adjacent H.adjacent v w r R)
    (hkr : k ≤ r) (hx : Near G.net.adj (G.vertex v) k x)
    (e : G.liftRel H R x y) : Near H.net.adj (H.vertex w) k y := by
  induction hx generalizing y with
  | self =>
    have he := lift_uniq h.matched e (show G.liftRel H R (G.vertex v) (H.vertex w) from h.root)
    rw [he]; exact .self _
  | hop ha hb ih =>
    obtain ⟨t,ht⟩ := match_fwd h (by omega) ha
    exact (ih (by omega) ht).hop ((lift_adj h.matched ht e).mp hb)

/-- Ordinary vertex ball isomorphisms induce marked incidence ball isomorphisms
at the same radius. -/
theorem incidence_iso (h : Isometry G.adjacent H.adjacent v w r R) :
    G.net.Iso H.net r (G.vertex v) (H.vertex w)
      (fun x y => G.liftRel H R x y ∧ Near G.net.adj (G.vertex v) r x) := by
  let Q := fun x y => G.liftRel H R x y ∧ Near G.net.adj (G.vertex v) r x
  have hm : Match (region G.net.adj (G.vertex v) r) (region H.net.adj (H.vertex w) r) Q := by
    refine ⟨fun e => mem_region.mpr e.2,fun e => mem_region.mpr (net_fwd h le_rfl e.2 e.1),
      ?_,?_,fun e f => lift_uniq h.matched.symm (lift_flip e.1) (lift_flip f.1),
      fun e f => lift_uniq h.matched e.1 f.1⟩
    · intro x hx
      obtain ⟨y,e⟩ := match_fwd h le_rfl (mem_region.mp hx)
      exact ⟨y,e,mem_region.mp hx⟩
    · intro y hy
      obtain ⟨x,e⟩ := match_fwd h.symm le_rfl (mem_region.mp hy)
      exact ⟨x,unflip e,net_fwd h.symm le_rfl (mem_region.mp hy) e⟩
  refine ⟨⟨hm,⟨h.root,.self _⟩,fun e f => lift_adj h.matched e.1 f.1⟩,?_,
    fun e f => lift_arc h.matched e.1 f.1⟩
  intro x y he
  cases x <;> cases y <;> first | rfl | exact False.elim he.1

theorem incidence (h : Isometry G.adjacent H.adjacent v w r R) :
    G.net.Related H.net r (G.vertex v) (H.vertex w) :=
  ⟨_,incidence_iso h⟩

end
end Cycles.Graph
