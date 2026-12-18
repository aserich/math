module
public import Bethe.PatternTree
public import Bethe.ProductEvents

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {W c : ℝ} {D : Data W} {P : Paint} {u : Pos} {r : ℕ}

abbrev Token (W : ℝ) := Site W × Bond W × Tip W
abbrev Env (W : ℝ) := Pos → Token W

def tokens (D : Data W) := D.sites.prod (D.bonds.prod D.palm)
def field (D : Data W) [D.Positive] := copies Pos (show Measure (Token W) from
  D.sites.prod (D.bonds.prod D.palm))

instance (D : Data W) [D.Positive] : IsProbabilityMeasure (tokens D) := by
  unfold tokens; infer_instance

instance (D : Data W) [D.Positive] : IsProbabilityMeasure (field D) := by
  unfold field;infer_instance

def symbol (P : Paint) (u : Pos) (z : Token W) : Tag :=
  if stem u then ⟨z.1.1,P.mark z.1.2.val,0,0⟩ else
    ⟨(root z.2.2).1,P.mark (root z.2.2).2.val,slot z.2.2,P.mark z.2.1.1.val⟩

namespace Pattern
variable (A : Pattern r)

def cell (P : Paint) (W : ℝ) (v : A.Node) : Set (Token W) :=
  {z | symbol P v z = A.info v}

def cylinder (P : Paint) (W : ℝ) : Set (Env W) := cyl (fun v : A.Node => v.val) (A.cell P W)

theorem cover (P : Paint) (r : ℕ) (z : Env W) : ∃ A : Pattern r, z ∈ A.cylinder P W := by
  let a := fun u => symbol P u (z u)
  have he (u) (h : ¬stem u) : (a u).slot < (a u).deg := by
    simpa only [a,symbol,ite_eq_right h] using slot_lt (z u).2.2
  have hi (b) : (a (top b)).slot = 0 ∧ (a (top b)).bond = 0 := by simp [a,symbol]
  refine ⟨grow r a he hi,?_⟩
  intro v
  exact (ite_eq_left (t:=a v.val) (e:=(default:Tag)) (show v.val ∈ visited a r from v.property)).symm

theorem cell_root (P : Paint) (W : ℝ) (b : Bool) :
    A.cell P W (A.base b) =
      siteCell P (A.deg (A.base b)) (A.info (top b)).site ×ˢ Set.univ := by
  ext z
  let a := A.info (top b)
  change symbol P (top b) z = a ↔ (P.mark z.1.2.val = a.site ∧ z.1.1 = a.deg) ∧ True
  have h : a.slot = 0 ∧ a.bond = 0 := A.init b
  rw [symbol,ite_eq_left (stem_top b)]
  revert h; cases a; simp [and_comm]; grind

theorem cell_child (P : Paint) (W : ℝ) (e : A.Link) :
    A.cell P W e.val =
      Set.univ ×ˢ ((ink P (A.info e.val).bond ×ˢ Set.univ) ×ˢ
        tipCell P (A.deg e.val) (A.info e.val).site (A.inPort e)) := by
  ext z
  let a := A.info e.val
  change symbol P e.val z = a ↔ True ∧ (P.mark z.2.1.1.val = a.bond ∧ True) ∧
    (P.mark (root z.2.2).2.val = a.site ∧ (root z.2.2).1 = a.deg) ∧ slot z.2.2 = a.slot
  rw [symbol,ite_eq_right e.property]
  cases a;simp [and_comm,and_left_comm,and_assoc]

theorem cell_meas (P : Paint) (W : ℝ) (v : A.Node) : MeasurableSet (A.cell P W v) := by
  by_cases hv : stem v.val
  · have he : v = A.base v.val.1 := Subtype.ext (as_top hv).symm
    rw [he,A.cell_root]
    exact (siteCell_meas ..).prod MeasurableSet.univ
  rw [A.cell_child P W ⟨v,hv⟩]
  exact MeasurableSet.univ.prod (((ink_meas ..).prod MeasurableSet.univ).prod (tipCell_meas ..))

theorem cylinder_meas (P : Paint) (W : ℝ) : MeasurableSet (A.cylinder P W) :=
  cyl_meas _ (A.cell_meas P W)

end Pattern
end
end Bethe.CM
