module
public import Cycles.Incidence

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset

variable (G : Graph)

def line (e f : G.E) := e ≠ f ∧ ∃ v, G.hasEnd e v ∧ G.hasEnd f v

def lineInfo (e : G.E) (n : ℕ) : G.net.Node → Prop
  | .inl f => ∃ k, 2*k ≤ n ∧ Near G.line e k f
  | .inr v => ∃ f k, 2*k+1 ≤ n ∧ Near G.line e k f ∧ G.hasEnd f v

variable {G} {e f : G.E} {s n : ℕ} {v : G.V}

theorem line_net (h : Near G.line e s f) :
    Near G.net.adj (G.edge e) (2*s) (G.edge f) := by
  induction h with
  | self => exact .self _
  | hop _ he ih =>
    obtain ⟨_,_,ha,hb⟩ := he
    rw [Nat.mul_succ]
    exact ih.trans (ha.near.trans (hb.near.symm G.net.adj_symm))

theorem line_info {x : G.net.Node} (h : Near G.net.adj (G.edge e) n x) :
    G.lineInfo e n x := by
  induction h with
  | self => exact ⟨0,by omega,.self _⟩
  | @hop k x y _hx ha ih =>
    cases x <;> cases y
    case inl.inl => exact (no_ee _ _ ha).elim
    case inr.inr => exact (no_vv _ _ ha).elim
    case inl.inr f v =>
      obtain ⟨j,hj,he⟩ := ih
      exact ⟨f,j,by omega,he,net_adj.mp ha⟩
    case inr.inl v f =>
      obtain ⟨g,j,hj,he,hg⟩ := ih
      rcases eq_or_ne g f with rfl|h
      · exact ⟨j,by omega,he⟩
      · exact ⟨j+1,by omega,he.hop ⟨h,v,hg,net_adj.mp (G.net.adj_symm _ _ ha)⟩⟩

/-- The site part is exactly the ball in the line graph. -/
theorem line_ball : f ∈ G.net.ball (2*s+1) (G.edge e) ↔ Near G.line e s f := by
  rw [Network.mem_ball]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := line_info h
    exact he.mono (by omega)
  · exact fun h => (line_net h).mono (by omega)

/-- The other part is exactly the set of endpoints of those edges. -/
theorem endpoints_ball :
    v ∈ G.net.factors (2*s+1) (G.edge e) ↔ ∃ i, Near G.line e s i ∧ G.hasEnd i v := by
  rw [Network.mem_factors]
  constructor
  · intro h
    obtain ⟨i,j,hj,he,hv⟩ := line_info h
    exact ⟨i,he.mono (by omega),hv⟩
  · rintro ⟨i,he,hv⟩
    exact (line_net he).trans hv.near

end
end Cycles.Graph
