module
public import Bethe.LayoutMass

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

namespace Pattern
variable {r : ℕ} {a : Pos → Tag} {A B : Pattern r}

theorem unique (ha : ∀ v : A.Node, a v = A.info v) (hb : ∀ v : B.Node, a v = B.info v) :
    A = B := by
  have he (u) (hu : u ∈ A.nodes) (hv : u ∈ B.nodes) :
      A.info u = B.info u := (ha ⟨_,hu⟩).symm.trans (hb ⟨_,hv⟩)
  have hn : A.nodes = B.nodes := by
    ext u
    induction u using pos_induction with
    | rootCase b => exact iff_of_true (A.first b) (B.first b)
    | stepCase v i ih =>
      rw [A.step,B.step]
      by_cases h : v ∈ A.nodes
      · rw [he _ h (ih.mp h),ih]
      exact iff_of_false (fun e => h e.1) (fun e => h (ih.mpr e.1))
  exact eq hn fun u hu => he _ hu (hn ▸ hu)

end Pattern

namespace Config
variable {C : Config} {W : ℝ} (P : Paint) (z : C.Pair W)

def readAt (v : C.V) (s e : ℕ) : C.V × Tag :=
  (v,⟨C.deg v,P.mark (z.1.2.1 v).val,s,e⟩)

def advance (v : C.V) (i : ℕ) : C.V × Tag :=
  if h : i < C.deg v then
    let a : C.Stub := ⟨v,⟨i,h⟩⟩
    let b := z.1.1.mate a
    readAt P z b.1 b.2.val (P.mark (z.1.2.2 (z.1.1.edge a)).val)
  else (v,default)

def explore : Pos → C.V × Tag
  | (b,[]) => readAt P z (z.2 b) 0 0
  | (b,j::l) =>
    let v := explore (b,l)
    advance P z v.1 (outlet (b,l) v.2 j)
termination_by u => u.2.length
decreasing_by simp

theorem explore_next (u : Pos) (j : ℕ) :
    explore P z (nextPos u j) =
    advance P z (explore P z u).1 (outlet u (explore P z u).2 j) := by
  obtain ⟨b,l⟩ := u
  rw [nextPos,explore]

end Config

namespace Layout
open Config
variable {r : ℕ} {A : Pattern r} {C : Config} (X : Layout A C) {W c : ℝ} {D : Data W} {P : Paint}

variable {z : C.Pair W}

theorem field_eq (hz : z ∈ X.event P W) (v : A.Node) :
    P.mark (z.1.2.1 (X.loc v)).val = (A.info v).site := hz.2.1 v

theorem weight_eq (hz : z ∈ X.event P W) (e : A.Link) :
    P.mark (z.1.2.2 (z.1.1.edge (X.request.a e))).val = (A.info e.val).bond := hz.2.2.1 e

theorem read_eq (hz : z ∈ X.event P W) (v : A.Node) :
    readAt P z (X.loc v) (A.info v).slot (A.info v).bond = (X.loc v,A.info v) := by
  rw [readAt,X.degree,X.field_eq hz];rfl

theorem advance_eq (hz : z ∈ X.event P W) (e : A.Link) :
    advance P z (X.loc (A.fromNode e)) (A.outPort e) = (X.loc e.val,A.info e.val) := by
  have hi : A.outPort e < C.deg (X.loc (A.fromNode e)) := by rw [X.degree];exact A.plug_lt e
  rw [advance,dite_eq_left hi]
  change readAt P z (z.1.1.mate (X.request.a e)).1 (z.1.1.mate (X.request.a e)).2.val
    (P.mark (z.1.2.2 (z.1.1.edge (X.request.a e))).val) = _
  rw [hz.1 e,X.weight_eq hz]
  exact X.read_eq hz e.val

theorem explore_eq (hz : z ∈ X.event P W) (v : A.Node) :
    explore P z v = (X.loc v,A.info v) := by
  obtain ⟨u,hu⟩ := v
  induction u using pos_induction with
  | rootCase b =>
    change explore P z (b,[]) = _
    rw [explore,hz.2.2.2]
    have he := X.read_eq hz (A.base b)
    change readAt P z (X.loc (A.base b)) (A.info (top b)).slot (A.info (top b)).bond = _ at he
    rw [(A.init b).1,(A.init b).2] at he
    exact he
  | stepCase u j ih =>
    rw [explore_next, ih ((A.step u j).mp hu).1]
    exact X.advance_eq hz ⟨⟨_,hu⟩,nonstem u j⟩

theorem unique {B : Pattern r} (Y : Layout B C)
    (hx : z ∈ X.event P W) (hy : z ∈ Y.event P W) : A = B :=
  Pattern.unique (a:=fun u => (explore P z u).2)
    (fun v => congrArg Prod.snd (X.explore_eq hx v))
    (fun v => congrArg Prod.snd (Y.explore_eq hy v))

theorem same {Y : Layout A C} (hx : z ∈ X.event P W) (hy : z ∈ Y.event P W) : X = Y :=
  Subtype.ext (funext fun v => congrArg Prod.fst ((X.explore_eq hx v).symm.trans (Y.explore_eq hy v)))

end Layout
end
end Bethe.CM
