module
public import Bethe.Grove
public import Bethe.ComponentVolume
public import Bethe.WeakEquivalence

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Graph
variable {G : Graph} {v u : G.V} {r : ℕ}

theorem close_inside (h : G.close v r u) :
    G.conn (G.inner (G.ball v r)) v u := by
  induction h with
  | self => exact conn.refl _
  | @hop n a b h e ih =>
    obtain ⟨e,he⟩ := e
    have hs : G.ball v n ⊆ G.ball v (n+1) :=
      fun _ hh => mem_ball.mpr ((mem_ball.mp hh).mono (Nat.le_succ _))
    apply (ih.mono (inner_mono hs)).trans
    have hi := he.inner (hs (mem_ball.mpr h)) (mem_ball.mpr (h.hop ⟨e,he⟩))
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact conn.edge hi
    exact (conn.edge hi).symm

theorem induced_ball (v : G.V) (r : ℕ) :
    G.comp (G.inner (G.ball v r)) v = G.ball v r := by
  ext u
  rw [mem_comp]
  refine ⟨fun h => ?_,fun h => close_inside (mem_ball.mp h)⟩
  apply (h.closed (S:=fun x => x ∈ G.ball v r) ?_).mp (in_ball _ _)
  exact fun e he => iff_of_true (mem_inner.mp he).1 (mem_inner.mp he).2

end Graph
namespace Model
open Graph

theorem count_once {I J : Type} (f : I → J) (s : Finset J)
    (h : ∀ g : J → ℝ≥0∞, (∑' i, g (f i)) = ∑ j ∈ s, g j) :
    ∃ e : I ≃ ↥s, ∀ i, (e i).val = f i := by
  have hh (j : J) : (∑' i, if f i = j then (1:ℝ≥0∞) else 0) = if j ∈ s then 1 else 0 := by
    simpa using h (fun k => if k = j then 1 else 0)
  have hm (i : I) : f i ∈ s := by
    by_contra he
    have ha := (le_tsum (fun k => if f k = f i then (1:ℝ≥0∞) else 0) i).trans_eq (hh (f i))
    simp [he] at ha
  have bi : Function.Bijective (fun i => (⟨f i,hm i⟩ : ↥s)) := by
    constructor
    · intro i j h
      have he := congrArg Subtype.val h
      change f i = f j at he
      by_contra hij
      have ha := (sum_le_tsum (f:=fun k => if f k = f j then (1:ℝ≥0∞) else 0)
        ({i,j} : Finset I)).trans_eq (hh (f j))
      rw [sum_insert (by simpa using hij : i ∉ ({j} : Finset I)),sum_singleton] at ha
      norm_num [he,hm] at ha
    intro j
    by_contra! h
    have ha := hh j.val
    rw [ite_eq_left j.property] at ha
    have hh' (i : I) : f i ≠ j.val := fun he => h i (Subtype.ext he)
    simp [hh'] at ha
  exact ⟨Equiv.ofBijective _ bi,fun _ => rfl⟩

variable {G : Graph} (M : Model G) {v u : G.V} {r R : ℕ}

def rootedBall (v : G.V) (r : ℕ) := M.grove (G.inner (G.ball v r))

/-- The non-backtracking words in the induced acyclic neighborhood
enumerate exactly its original vertices, with all inherited incidences. -/
theorem rootedBall_equiv (h : G.Forest (G.ball v r)) :
    ∃ e : (M.rootedBall v r).Vertex v ≃ ↥(G.ball v r),
      ∀ i, (e i).val = (M.rootedBall v r).arrival v i.val := by
  refine count_once _ _ (fun g => ?_)
  refine ((M.rootedBall v r).sum_vertices g v).trans ?_
  exact (M.grove_mass h (Subset.refl _) g v).trans
    (congrArg (fun s => ∑ x ∈ s, g x) (induced_ball v r))

end Model
end
end Bethe
