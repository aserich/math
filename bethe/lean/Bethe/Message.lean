module
public import Bethe.Response

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {x y : G.V → ℝ} {u v : G.Dart → ℝ} {i : G.V} {z : G.Dart}


def msg (x : G.V → ℝ) (z : G.Dart) :=
  logOdds M.c (send M.c (M.w z.1) (x (G.src z)) (x (G.dst z)))

def receive (u : G.Dart → ℝ) (z : G.Dart) := g M.c (M.w z.1) (u (G.rev z))
def strength (u : G.Dart → ℝ) (i : G.V) := M.b i + G.star i (M.receive u)
def update (u : G.Dart → ℝ) (z : G.Dart) :=
  M.b (G.src z) + ∑ j ∈ G.children z, M.receive u j

def BP (u : G.Dart → ℝ) := ∀ z, u z = M.update u z

theorem update_add (u : G.Dart → ℝ) (z : G.Dart) :
    M.update u z + M.receive u z = M.strength u (G.src z) := by
  rw [update,strength,add_assoc,star_erase]

variable {M}

theorem Optimizer.send (h : M.Optimizer x) (z : G.Dart) :
    spin M.c (M.msg x z) = Bethe.send M.c (M.w z.1) (x (G.src z)) (x (G.dst z)) := by
  have hf := send_fit M.hc (M.hw z.1) ((h.1 (G.src z)).unit M.hc) ((h.1 (G.dst z)).unit M.hc)
  obtain ⟨h0,h1⟩ := hf.send_inner M.hc (M.hw _) (h.interior _).1 (h.interior _).2
  exact spin_odds M.hc h0 h1

theorem Optimizer.received (h : M.Optimizer x) (z : G.Dart) :
    M.receive (M.msg x) z = incoming M.c (M.w z.1) (x (G.src z)) (x (G.dst z)) := by
  rw [receive,g_shift M.hc (M.hw _),h.send,fst_rev,src_rev,dst_rev]
  rfl

theorem Optimizer.spin (h : M.Optimizer x) (i : G.V) :
    x i = Bethe.spin M.c (M.strength (M.msg x) i) := by
  rw [strength,show M.receive (M.msg x) = _ from funext h.received]
  exact h.stationary i

theorem Optimizer.bp (h : M.Optimizer x) : M.BP (M.msg x) := by
  intro z
  apply add_right_cancel (b:=M.receive (M.msg x) z)
  rw [update_add,← odds_spin M.hc (M.strength _ _),← h.spin,h.received]
  have hf := send_fit M.hc (M.hw z.1) ((h.1 (G.src z)).unit M.hc) ((h.1 (G.dst z)).unit M.hc)
  exact (hf.odds M.hc (M.hw _) (h.interior _).1 (h.interior _).2).symm

theorem BP.balance (h : M.BP u) (z : G.Dart) :
    u z + M.receive u z = M.strength u (G.src z) := by
  rw [h z,M.update_add]

end
end Bethe.Model
