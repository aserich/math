module
public import Cycles.PortShares

@[expose] public section
namespace Cycles.System.PortTrial
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {b s d : ℕ} {D : ℝ} {G H : System b} {i : G.V} {j : H.V}
    {R : G.net.Node → H.net.Node → Prop}

variable (q : PortTrial b s)

theorem local_match (h : G.net.Iso H.net (s+2) (G.net.var i) (H.net.var j) R)
    {o : G.Orders} {p : H.Orders} (ho : sameNumbers (G := G) (H := H) R o p)
    (u : Sample G.V) (v : Sample H.V) (hu : Agree (fun a b => R (G.net.var a) (H.net.var b)) u v) :
    q.localScore G i o u = q.localScore H j p v := by
  have he := q.nearby h ho (by omega : 0+s ≤ _) (.self _) h.base.root hu
  rw [localScore,localScore,he]
  apply congrArg (_ + ·)
  refine (leg_match h (by omega)).sum _ _ ?_
  intro a t ha
  have hm : G.mark a.1 = H.mark t.1 := h.marks ha.1
  apply congrArg₂ (· / ·)
  · apply term_match h (by omega) ha.1 (leg_inc ha.2.2.1)
    intro x y hxy hx
    rw [Policy.output,Policy.output,q.nearby h ho (by omega : 2+s ≤ _)
      ((Network.inc_near (leg_inc ha.2.2.1)).trans (Network.scope_near hx)) hxy hu,(hu hxy).2]
  · exact congrArg (fun m => (m.arity:ℝ)) hm

theorem root_invariant : (balls b).Invariant (s+2+1) q.root := by
  rintro ⟨G,i⟩ ⟨H,j⟩ ⟨R,h⟩
  apply match_orders h
  intro o p hop
  have ha := h.sub h.base.root (.self 0) (by omega : 0+(s+2) ≤ s+2+1)
  exact ha.vars.integral _ _ (q.meas_local G i o) (q.local_match ha hop)

def Vμ (μ : Law b) := (balls b).eval μ (s+2+1) q.root

def pressure (μ : Law b) := ⨆ s, ⨆ p : PortTrial b s, p.Vμ μ

theorem trial_bound (h : G.Admissible d D) : q.value G ≤ bound b d D := by
  rw [at_root]
  exact (abs_le.mp (G.sample.law.abs_bound (f := fun i => q.root (G.sample.atRoot i))
    (fun i => q.root_bound G h i))).2

variable {Gs : ℕ → System b} {μ : Law b}

theorem uniform_limit (h : ∀ j, (Gs j).Admissible d D) (ht : FiniteTables Gs)
    (hc : Locally Gs μ) (s : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p : PortTrial b s, |p.value (Gs j) - p.Vμ μ| < ε := by
  have hh := Balls.uniform hc (finite_types h ht) (s+2+1) (bound b d D) he
  filter_upwards [hh] with j hj p
  rw [at_root]
  exact hj _ p.root_invariant (fun k i => p.root_bound (Gs k) (h k) i)

/-- Theorem 6 with independent uniform orderings at the variables.
The limit uses the expected root score, with one share per incidence. -/
theorem formula (h : ∀ j, (Gs j).Admissible d D) (ht : FiniteTables Gs) (hc : Locally Gs μ) :
    Tendsto (fun j => (Gs j).P) atTop (𝓝 (pressure μ)) :=
  variational_limit (Y := PortTrial b) (f := fun j _ p => p.value (Gs j))
    (g := fun _ p => p.Vμ μ) (uniform_limit h ht hc)
    (fun j _ p => p.upper (Gs j))
    (fun j s hs => near (h j) s hs) (vanish b d D)
    (fun j _ p => p.trial_bound (h j))

theorem same_limit (h : ∀ j, (Gs j).Admissible d D) (ht : FiniteTables Gs) (hc : Locally Gs μ) :
    pressure μ = System.pressure μ :=
  tendsto_nhds_unique (formula h ht hc) (System.formula h ht hc)

end
end Cycles.System.PortTrial
