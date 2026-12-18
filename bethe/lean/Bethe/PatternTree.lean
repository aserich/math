module
public import Bethe.Patterns

@[expose] public section
namespace Bethe.CM.Pattern
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {r : ℕ} (A : Pattern r)


def deg (v : A.Node) := (A.info v).deg

def roots : Bool ≃ {v : A.Node // stem v.val} where
  toFun b := ⟨A.base b,stem_top b⟩
  invFun v := v.val.val.1
  left_inv _ := rfl
  right_inv v := Subtype.ext (Subtype.ext (as_top v.property))

theorem prod_nodes {M : Type*} [CommMonoid M] (f : A.Node → M) :
    (∏ v, f v) = (∏ b, f (A.base b)) * ∏ e : A.Link, f e.val := by
  let e := (Equiv.sumCongr A.roots (Equiv.refl A.Link)).trans
    (Equiv.sumCompl (fun v : A.Node => stem v.val))
  rw [← Equiv.prod_comp e f,Fintype.prod_sum_type]
  rfl

theorem incoming (e : A.Link) : parent e.val.val ∈ A.nodes ∧ depth (parent e.val.val) < r ∧
    ordinal e.val.val < arity (parent e.val.val) (A.info (parent e.val.val)) := by
  rw [← A.step,as_next e.property]
  exact e.val.property

def fromNode (e : A.Link) : A.Node := ⟨_,(A.incoming e).1⟩
def outPort (e : A.Link) := outlet (A.fromNode e) (A.info (A.fromNode e)) (ordinal e.val.val)
def inPort (e : A.Link) := (A.info e.val).slot

theorem plug_lt (e : A.Link) : A.outPort e < A.deg (A.fromNode e) :=
  outlet_lt (A.incoming e).2.2
theorem socket_lt (e : A.Link) : A.inPort e < A.deg e.val :=
  A.legal _ e.val.property e.property

theorem deeper (e : A.Link) : depth (A.fromNode e) + 1 = depth e.val := below_parent e.property

theorem out_inj {e f : A.Link} (h : A.fromNode e = A.fromNode f)
    (hi : A.outPort e = A.outPort f) : e = f := by
  unfold outPort at hi
  rw [h] at hi
  have he := outlet_inj _ _ hi
  have hv : parent e.val.val = parent f.val.val := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext ((as_next e.property).symm.trans
    ((congrArg₂ nextPos hv he).trans (as_next f.property))))

theorem out_ne {e f : A.Link} (h : A.fromNode e = f.val) : A.outPort e ≠ A.inPort f := by
  unfold outPort
  rw [h]
  exact outlet_ne f.property _ _

theorem incident {v : A.Node} (hv : depth v.val < r) {i : ℕ} (hi : i < A.deg v) :
    (∃ e : A.Link, e.val = v ∧ A.inPort e = i) ∨
      ∃ e : A.Link, A.fromNode e = v ∧ A.outPort e = i := by
  rcases port_split (A.legal v.val v.property) hi with ⟨ha,hb⟩ | ⟨j,hj,he⟩
  · exact .inl ⟨⟨v,ha⟩,rfl,hb.symm⟩
  have hu := (A.step v.val j).mpr ⟨v.property,hv,hj⟩
  exact .inr ⟨⟨⟨_,hu⟩,nonstem _ _⟩,rfl,he⟩

end
end Bethe.CM.Pattern
