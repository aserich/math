module
public import Bethe.EnvWalk
public import Bethe.Drawing

@[expose] public section
namespace Bethe.CM.Pattern
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

open Env

variable {W : ℝ} (D : Data W) [D.Positive] {r : ℕ} {A : Pattern r}
  {P : Paint} {z : Env W} (hz : z ∈ A.cylinder P W)

include hz in
theorem symbol_eq (v : A.Node) : symbol P v (z v) = A.info v := hz v

include hz in
theorem walk_degree (v : A.Node) : (walk D P z v).1.1 = A.deg v := by
  rw [(walk_data D P z v).1,symbol_eq hz]
  rfl

include hz in
theorem walk_out (e : A.Link) :
    direction P z (A.fromNode e) (ordinal e.val.val) = A.outPort e := by
  rw [direction,symbol_eq hz]
  rfl

def walkPorts (v : A.Node) (hv : (walk D P z v).1.1 = A.deg v) :
    Fin (A.deg v) ≃ ↥(D.limitTree.ports (walk D P z v)) where
  toFun i := ⟨i.val,mem_range.mpr (i.isLt.trans_eq hv.symm)⟩
  invFun i := ⟨i.val,(mem_range.mp i.property).trans_eq hv⟩
  left_inv _ := rfl
  right_inv _ := rfl

def draw (hz : z ∈ A.cylinder P W) : A.Drawing P D.limitTree where
  vertex v := walk D P z v
  ports v := walkPorts D (P:=P) (z:=z) v (walk_degree D hz v)
  field v := by
    change P.mark (walk D P z v).1.2.val = _
    rw [(walk_data D P z v).2,symbol_eq hz]
  step e := by
    change D.branches.move (walk D P z (A.fromNode e)) (A.outPort e) = _
    rw [← walk_out hz,← walk_step]
    exact congrArg (walk D P z) (as_next e.property)
  reverse e := by
    change D.branches.back (walk D P z (A.fromNode e)) (A.outPort e) = A.inPort e
    rw [← walk_out hz,walk_back]
    have he : nextPos (A.fromNode e) (ordinal e.val.val) = e.val := as_next e.property
    rw [he,symbol_eq hz]
    rfl
  bond e := by
    change P.mark (D.limitTree.w (walk D P z (A.fromNode e)) (A.outPort e)) = _
    rw [← walk_out hz,walk_bond]
    have he : nextPos (A.fromNode e) (ordinal e.val.val) = e.val := as_next e.property
    rw [he,symbol_eq hz]

end
end Bethe.CM.Pattern
