module
public import Cycles.PortOrders

@[expose] public section
namespace Cycles.System
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {b s d : ℕ} {D : ℝ} {G H : System b} {i : G.V} {j : H.V}
    {R : G.net.Node → H.net.Node → Prop}

/-- The extra step reveals all the incidences at boundary variables.
Hence the restriction of the product of port orders can be coupled
even when the two graphs have different numbers of variables. -/
theorem match_orders (h : G.net.Iso H.net (s+1) (G.net.var i) (H.net.var j) R)
    (f : G.Orders → ℝ) (g : H.Orders → ℝ)
    (hf : ∀ o p, sameNumbers (G := G) (H := H)
      (fun a b => R a b ∧ Near G.net.adj (G.net.var i) s a) o p → f o = g p) :
    G.portLaw.E f = H.portLaw.E g := by
  let e (x : G.V) (y : H.V)
      (a : R (G.net.var x) (H.net.var y) ∧ Near G.net.adj (G.net.var i) s (G.net.var x)) :=
    leg_match (h.sub a.1 a.2 (le_refl (s+1))) le_rfl
  have ha := h.sub h.base.root (.self 0) (by omega : 0+s ≤ s+1)
  apply ha.vars.uniform_fibers (X := G.Ordering) (Y := H.Ordering)
    (fun x y a => reindex (e x y a))
  intro o p hk
  apply hf
  intro x y he t u hv hp
  rw [hk he]
  exact reindex_at (e x y he) _ ⟨⟨hv.1,Network.inc_near (leg_inc t.property)⟩,
    hp,t.property,u.property⟩

/-- Order policies observing the port numbers on the incidences of the
induced ball, factor slots, priorities and earlier uniforms. -/
structure PortTrial (b s : ℕ) where
  use : ∀ G : System b, G.Orders → Policy G.V (Spin b)
  same : ∀ {G H : System b} {i j R}, G.net.Iso H.net s (G.net.var i) (H.net.var j) R →
    ∀ o p, sameNumbers (G := G) (H := H) R o p →
    ∀ w : Sample G.V, ∀ z : Sample H.V,
    (∀ ⦃a b⦄, R (G.net.var a) (H.net.var b) → z.1 b = w.1 a) →
    (∀ ⦃a b⦄, R (G.net.var a) (H.net.var b) → w.1 a < w.1 i → z.2 b = w.2 a) →
    (use G o).p w i = (use H p).p z j

def ignorePorts (q : Trial b s) : PortTrial b s where
  use K _ := q.use K.net
  same h _ _ _ := q.same h

instance : Nonempty (PortTrial b s) := ⟨ignorePorts (Classical.arbitrary (Trial b s))⟩

namespace PortTrial

variable (q : PortTrial b s) {o : G.Orders} {p : H.Orders}

theorem nearby {x : G.V} {y : H.V} {l r : ℕ}
    (h : G.net.Iso H.net r (G.net.var i) (H.net.var j) R)
    (ho : sameNumbers (G := G) (H := H) R o p)
    (hl : l+s ≤ r) (hx : Near G.net.adj (G.net.var i) l (G.net.var x))
    (he : R (G.net.var x) (H.net.var y))
    {w : Sample G.V} {z : Sample H.V}
    (hw : Agree (fun a b => R (G.net.var a) (H.net.var b)) w z) :
    (q.use G o).p w x = (q.use H p).p z y :=
  q.same (h.sub he hx hl) o p
    (fun _ _ a _ _ a' => ho a.1 _ _ a'.1) w z
    (fun _ _ ha => (hw ha.1).1) (fun _ _ ha _ => (hw ha.1).2)

variable (G)

def value := G.portLaw.E (fun o => (q.use G o).value G.energy / G.n)

theorem upper : q.value G ≤ G.P :=
  (G.portLaw.mono (g := fun _ => G.P) (fun o =>
    div_le_div_of_nonneg_right ((q.use G o).upper _) G.n_pos.le)).trans_eq (G.portLaw.const _)

theorem baseline (q : Trial b s) : (ignorePorts q).value G = G.value q := G.portLaw.const (G.value q)

def optimum (s : ℕ) := ⨆ p : PortTrial b s, p.value G

variable {G}
theorem near (h : G.Admissible d D) (s : ℕ) (hs : 1 ≤ s) :
    ∃ p : PortTrial b s, G.P ≤ p.value G + constant b d D / √(s:ℝ) := by
  obtain ⟨p,hp⟩ := near_rule h s hs
  exact ⟨ignorePorts p, by rwa [baseline]⟩

/-- Theorem 6 with optional independent variable-side port numbers. -/
theorem finite (h : G.Admissible d D) (s : ℕ) (hs : 1 ≤ s) :
    0 ≤ G.P - optimum G s ∧ G.P - optimum G s ≤ constant b d D / √(s:ℝ) := by
  obtain ⟨p,hp⟩ := near h s hs
  have hb : BddAbove (Set.range (fun p : PortTrial b s => p.value G)) :=
    ⟨G.P, Set.forall_mem_range.mpr (fun p => p.upper G)⟩
  exact ⟨sub_nonneg.mpr (ciSup_le (fun p => p.upper G)),sub_le_iff_le_add'.mpr
    (hp.trans (add_le_add (le_ciSup hb p) le_rfl))⟩

end PortTrial
end
end Cycles.System
