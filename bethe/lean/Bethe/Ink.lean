module
public import Bethe.SoficLimit

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-! Colored observations used for the order-rule comparison. Colors
may remember both local marks and finite partitions of random labels.
No port index is recorded. -/
structure Ink (T : Tree) where
  vertex : T.V → ℕ
  edge : T.V → ℕ → ℕ
  reverse : ∀ v, ∀ i ∈ T.ports v, T.flip edge v i = edge v i

namespace Ink
variable {T S : Tree} (X : T.Ink) (Y : S.Ink) {r s : ℕ}

def measurable := Measurable X.vertex ∧ ∀ i, Measurable fun v => X.edge v i

def node : ℕ → T.V → ℕ
  | 0, v => number (X.vertex v,T.degree v)
  | r+1, v => number (node r v,bag fun i : T.ports v => (X.edge v i.val,node r (T.move v i.val)))

def face (r : ℕ) (v : T.V) (i : ℕ) :=
  number (X.edge v i,min (X.node r v) (X.node r (T.move v i)),
    max (X.node r v) (X.node r (T.move v i)))

def plain (T : Tree) (P : Paint) : T.Ink :=
  ⟨P.mark ∘ T.b,fun v i => P.mark (T.w v i),fun v i hi => congrArg P.mark (T.same v i hi)⟩

theorem plain_node (P : Paint) (r : ℕ) (v : T.V) : (plain T P).node r v = T.code P r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih => simp only [node,code,ih];rfl

variable {X Y} {v : T.V} {u : S.V} {i j : ℕ}

theorem measurable.node (h : X.measurable) (r : ℕ) : Measurable (X.node r) := by
  induction r with
  | zero => exact meas_discrete number (h.1.prodMk T.mdegree)
  | succ r ih =>
    exact meas_bag (f:=fun v i => (X.edge v i,X.node r (T.move v i))) T.mp ih
      fun i => (h.2 i).prodMk (ih.comp (T.mm i))

theorem measurable.face (h : X.measurable) (r i : ℕ) : Measurable fun v => X.face r v i :=
  meas_discrete number ((h.2 i).prodMk (((h.node r).min ((h.node r).comp (T.mm i))).prodMk
    ((h.node r).max ((h.node r).comp (T.mm i)))))

theorem face_rev (X : T.Ink) (r : ℕ) (hi : i ∈ T.ports v) :
    X.face r (T.move v i) (T.back v i) = X.face r v i := by
  simp only [face,T.reverse _ _ hi,
    show X.edge _ _ = _ from X.reverse v i hi,min_comm (X.node r (T.move v i)),
    max_comm (X.node r (T.move v i))]

theorem face_iff : X.face r v i = Y.face r u j ↔ X.edge v i = Y.edge u j ∧
    (X.node r v = Y.node r u ∧ X.node r (T.move v i) = Y.node r (S.move u j) ∨
     X.node r v = Y.node r (S.move u j) ∧ X.node r (T.move v i) = Y.node r u) := by
  simp only [face,number_inj.eq_iff,Prod.mk.injEq]
  exact and_congr_right (fun _ => by omega)

theorem step : X.node (r+1) v = Y.node (r+1) u ↔
    X.node r v = Y.node r u ∧ ∃ e : ↥(T.ports v) ≃ ↥(S.ports u), ∀ i,
      X.edge v i.val = Y.edge u (e i).val ∧
      X.node r (T.move v i.val) = Y.node r (S.move u (e i).val) := by
  rw [node,node,number_inj.eq_iff,Prod.mk.injEq,bag_equiv]
  simp only [Prod.mk.injEq]

theorem smaller (h : X.node s v = Y.node s u) (hr : r ≤ s) : X.node r v = Y.node r u := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih (step.mp h).1

theorem base (h : X.node r v = Y.node r u) :
    X.vertex v = Y.vertex u ∧ T.degree v = S.degree u :=
  Prod.mk.inj (number_inj (smaller h (Nat.zero_le _)))

theorem star_match {A : Type*} [AddCommMonoid A] {f : T.V → ℕ → A} {g : S.V → ℕ → A}
    (h : X.node (r+1) v = Y.node (r+1) u)
    (he : ∀ i ∈ T.ports v, ∀ j ∈ S.ports u,
      X.edge v i = Y.edge u j → X.node r (T.move v i) = Y.node r (S.move u j) →
        f v i = g u j) : T.star f v = S.star g u := by
  obtain ⟨e,hh⟩ := (step.mp h).2
  unfold star
  rw [← sum_attach,← sum_attach (S.ports u)]
  exact Fintype.sum_equiv e (fun i => f v i.val) (fun j => g u j.val)
    (fun i => he i.val i.property (e i).val (e i).property (hh i).1 (hh i).2)

theorem map {X' : T.Ink} {Y' : S.Ink} (h : X.node r v = Y.node r u)
    (hv : ∀ v u, X.vertex v = Y.vertex u → X'.vertex v = Y'.vertex u)
    (he : ∀ v u i j, X.edge v i = Y.edge u j → X'.edge v i = Y'.edge u j) :
    X'.node r v = Y'.node r u := by
  induction r generalizing v u with
  | zero => exact congrArg number (Prod.ext (hv _ _ (base h).1) (base h).2)
  | succ r ih =>
    obtain ⟨h₀,e,he'⟩ := step.mp h
    exact step.mpr ⟨ih h₀,e,fun i => ⟨he _ _ _ _ (he' i).1,ih (he' i).2⟩⟩

theorem face_map {X' : T.Ink} {Y' : S.Ink} (h : X.face r v i = Y.face r u j)
    (hv : ∀ v u, X.vertex v = Y.vertex u → X'.vertex v = Y'.vertex u)
    (he : ∀ v u i j, X.edge v i = Y.edge u j → X'.edge v i = Y'.edge u j) :
    X'.face r v i = Y'.face r u j := by
  obtain ⟨h₀,hh⟩ := face_iff.mp h
  exact face_iff.mpr ⟨he _ _ _ _ h₀,hh.imp (fun g => ⟨map g.1 hv he,map g.2 hv he⟩)
    (fun g => ⟨map g.1 hv he,map g.2 hv he⟩)⟩

end Ink
end
end Bethe.Tree
