module
public import Bethe.EnvView

@[expose] public section
namespace Bethe.CM.Env
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {W : ℝ} (D : Data W) [D.Positive]

variable (P : Paint) (z : Env W)

def direction (u : Pos) (j : ℕ) := outlet u (symbol P u (z u)) j

/-- Move through the rerooted Galton--Watson tree in slot order.
The incoming slot at every nonroot is skipped. -/
def walk : Pos → D.branches.V
  | (b,[]) => view D z b
  | (b,j::l) => D.branches.move (walk (b,l)) (direction P z (b,l) j)
termination_by u => u.2.length
decreasing_by simp

theorem walk_top (b : Bool) : walk D P z (top b) = view D z b := by
  change walk D P z (b,[]) = _
  rw [walk]

theorem walk_step (u : Pos) (j : ℕ) :
    walk D P z (nextPos u j) =
    D.branches.move (walk D P z u) (direction P z u j) := by
  obtain ⟨b,l⟩ := u
  rw [nextPos,walk]

theorem arm (u : Pos) (j : ℕ) :
    (walk D P z u).2 (direction P z u j) = D.fresh.view (branch D z u j) := by
  induction u using pos_induction generalizing j with
  | rootCase b =>
    rw [walk_top,direction,outlet,ite_eq_left (stem_top b),view_child]
  | stepCase u i ih =>
    rw [walk_step,Branch.move,ih i]
    have he : direction P z (nextPos u i) j =
        skip (D.branches.port (D.fresh.view (branch D z u i)).2) j := by
      rw [direction,outlet,ite_eq_right (nonstem _ _),symbol,ite_eq_right (nonstem _ _)]
      rfl
    rw [he,Branch.at_skip,branch_child]

theorem walk_site (u : Pos) (j : ℕ) :
    (walk D P z (nextPos u j)).1 = root (z (nextPos u j)).2.2 := by
  rw [walk_step,Branch.move,arm]
  rfl

theorem walk_back (u : Pos) (j : ℕ) :
    D.branches.back (walk D P z u) (direction P z u j) =
      (symbol P (nextPos u j) (z (nextPos u j))).slot := by
  rw [Branch.back,arm,symbol,ite_eq_right (nonstem _ _)]
  rfl

theorem walk_bond (u : Pos) (j : ℕ) :
    P.mark (D.limitTree.w (walk D P z u) (direction P z u j)) =
      (symbol P (nextPos u j) (z (nextPos u j))).bond := by
  change P.mark ((walk D P z u).2 (direction P z u j)).1.1.val = _
  rw [arm,symbol,ite_eq_right (nonstem _ _)]
  rfl

theorem walk_data (u : Pos) :
    (walk D P z u).1.1 = (symbol P u (z u)).deg ∧
      P.mark (walk D P z u).1.2.val = (symbol P u (z u)).site := by
  induction u using pos_induction with
  | rootCase b =>
    rw [walk_top,symbol,ite_eq_left (stem_top b)]
    exact ⟨rfl,rfl⟩
  | stepCase u j _ =>
    rw [walk_site,symbol,ite_eq_right (nonstem _ _)]
    exact ⟨rfl,rfl⟩

end
end Bethe.CM.Env
