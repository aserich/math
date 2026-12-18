module
public import Bethe.Scope

@[expose] public section
namespace Bethe.Plan
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {v : T.V} {u : S.V} {i j r k s : ℕ} {P : Paint} {Q : Palette}
  {c W δ : ℝ} {d : ℕ}

variable (B : Plan) {X : T.Decor} {Y : S.Decor}


def accepts (t : ℝ) (i : Set.range B.f) := t ≤ i.val

/-- Countable marks suffice for the comparison even though the
toss and the priority on each edge are continuous random variables. -/
def key (a : ℕ) (z : Pair) : ℕ := by
  letI : Finite (Set.range B.f) := B.small
  exact number (a,B.D.bin z.1,B.D.coin z.2,B.accepts z.2)

theorem key_iff {a b : ℕ} {x y : Pair} :
    B.key a x = B.key b y ↔ a=b ∧ B.D.bin x.1 = B.D.bin y.1 ∧
      B.D.coin x.2 = B.D.coin y.2 ∧ B.accepts x.2 = B.accepts y.2 := by
  simp only [key,number_inj.eq_iff,Prod.mk.injEq]

theorem key_result (ht : T.Exact Q) (hs : S.Exact Q)
    (h : (X.ink Q.toPaint B.key).face B.r v i = (Y.ink Q.toPaint B.key).face B.r u j) :
    Q.mark (T.w v i) = Q.mark (S.w u j) ∧ B.prob X v i = B.prob Y u j ∧
    (B.fired X v i ↔ B.fired Y u j) := by
  obtain ⟨hw,hb,_,hc⟩ := B.key_iff.mp (Tree.Ink.face_iff.mp h).1
  have he : B.prob X v i = B.prob Y u j := by
    refine congrArg B.f (B.D.view_iff.mpr ⟨hb,Tree.Ink.face_map h ?_ ?_⟩)
    · exact fun a b ha => congrArg B.D.P.mark
        ((ht.1 a).symm.trans ((congrArg Q.read ha).trans (hs.1 b)))
    intro a b l n hx
    obtain ⟨hw,hb,hc,_⟩ := B.key_iff.mp hx
    dsimp only [Scope.scene,Tree.Decor.ink,Scope.tag]
    rw [ht.weight_eq hs hw,hb,hc]
  exact ⟨hw,he,by
    rw [fired,fired,← he]
    exact (congrFun hc ⟨B.prob X v i,Set.mem_range_self _⟩).to_iff⟩

theorem point_eq (ht : T.Exact Q) (hs : S.Exact Q)
    (h : (X.ink Q.toPaint B.key).node (B.r+k+1) v =
      (Y.ink Q.toPaint B.key).node (B.r+k+1) u) :
    B.point X c k v = B.point Y c k u := by
  have hr : Tree.Ink.Respects (X.ink Q.toPaint B.key) (Y.ink Q.toPaint B.key)
      Q.toPaint B.r (B.mask X) (B.mask Y) := by
    refine ⟨fun _ _ h => h,?_⟩
    intro a b l _ n _ he
    exact ⟨(B.key_result ht hs he).1,(B.key_result ht hs he).2.2⟩
  have hb : T.b v = S.b u :=
    (ht.1 v).symm.trans ((congrArg Q.read (Tree.Ink.base h).1).trans (hs.1 u))
  rw [point,point,hb,Tree.match_bonus ((B.mask X).exact ht) ((B.mask Y).exact hs) c (hr.filtered h)]
  congr 2
  refine Tree.Ink.star_face (Tree.Ink.smaller h (show B.r+1 ≤ B.r+k+1 by omega)) ?_
  intro a _ b _ he
  obtain ⟨hw,hp,_⟩ := B.key_result ht hs he
  rw [pay,pay,hp,ht.weight_eq hs hw]

def avg (X : Tree) (c : ℝ) (k : ℕ) (v : X.V) :=
  ∫ z : Ω, B.point X.random c k (v,z) ∂Labels.law

theorem avg_eq (ht : T.Exact Q) (hs : S.Exact Q)
    (h : T.code Q.toPaint (B.r+k+1) v = S.code Q.toPaint (B.r+k+1) u) :
    B.avg T c k v = B.avg S c k u := by
  have he : (Tree.Ink.plain T Q.toPaint).node (B.r+k+1) v =
      (Tree.Ink.plain S Q.toPaint).node (B.r+k+1) u := by
    rwa [Tree.Ink.plain_node,Tree.Ink.plain_node]
  have hm : Measurable (fun z : Ω => B.point T.random c k (v,z)) :=
    (B.point_meas T.random _ _).comp (measurable_const.prodMk measurable_id)
  exact Tree.Ink.sprinkle_integral labelLaw B.key he hm
    (fun _ _ eq => B.point_eq (X:=T.random) (Y:=S.random)
      (Q:=Q) ⟨fun x => ht.1 x.1,fun x => ht.2 x.1⟩ ⟨fun y => hs.1 y.1,fun y => hs.2 y.1⟩ eq)

end
end Bethe.Plan
