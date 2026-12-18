module
public import Bethe.Window

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


structure Mask (T : Tree) where
  use : T.V → ℕ → Prop
  test : ∀ i, MeasurableSet {v | use v i}
  rev : ∀ v, ∀ i ∈ T.ports v, use v i ↔ T.flip use v i

variable {T S : Tree} {X : T.Ink} {Y : S.Ink} {r s : ℕ}
    {v : T.V} {u : S.V} {i j : ℕ} {P : Paint} {Q : Palette}


def Mask.tree (D : T.Mask) := T.prune D.use D.test D.rev
theorem Mask.exact (D : T.Mask) (h : T.Exact Q) : D.tree.Exact Q := h
def Decision.mask (F : T.Decision) : T.seeds.Mask := ⟨F.kept,F.mkept,F.reverse⟩

namespace Ink

theorem face_smaller (h : X.face s v i = Y.face s u j) (hr : r ≤ s) :
    X.face r v i = Y.face r u j := by
  obtain ⟨h₀,he⟩ := face_iff.mp h
  exact face_iff.mpr ⟨h₀,he.imp (fun g => ⟨smaller g.1 hr,smaller g.2 hr⟩)
    (fun g => ⟨smaller g.1 hr,smaller g.2 hr⟩)⟩

theorem face_step (h : X.node (r+1) v = Y.node (r+1) u) (hi : i ∈ T.ports v) :
    ∃ j ∈ S.ports u, X.face r v i = Y.face r u j := by
  obtain ⟨h₀,e,he⟩ := step.mp h
  let a := (⟨i,hi⟩ : T.ports v)
  exact ⟨_,(e a).property,face_iff.mpr ⟨(he a).1,.inl ⟨h₀,(he a).2⟩⟩⟩

theorem star_face {A : Type*} [AddCommMonoid A] {f : T.V → ℕ → A} {g : S.V → ℕ → A}
    (h : X.node (r+1) v = Y.node (r+1) u)
    (he : ∀ i ∈ T.ports v, ∀ j ∈ S.ports u,
      X.face r v i = Y.face r u j → f v i = g u j) : T.star f v = S.star g u :=
  star_match h fun i hi j hj h₀ hc =>
    he i hi j hj (face_iff.mpr ⟨h₀,.inl ⟨(step.mp h).1,hc⟩⟩)

structure Respects (X : T.Ink) (Y : S.Ink) (P : Paint) (s : ℕ) (D : T.Mask) (E : S.Mask) : Prop where
  color : ∀ v u, X.vertex v = Y.vertex u → P.mark (T.b v) = P.mark (S.b u)
  follow : ∀ v u, ∀ i ∈ T.ports v, ∀ j ∈ S.ports u, X.face s v i = Y.face s u j →
    P.mark (T.w v i) = P.mark (S.w u j) ∧ (D.use v i ↔ E.use u j)

theorem Respects.filtered {D : T.Mask} {E : S.Mask} (hd : Respects X Y P s D E)
    (h : X.node (s+r+1) v = Y.node (s+r+1) u) :
    D.tree.code P r v = E.tree.code P r u := by
  induction r using Nat.strong_induction_on generalizing v u with
  | ind r ih =>
  obtain ⟨h₀,e,he⟩ := step.mp h
  have hh (a : T.ports v) :=
    hd.follow v u a.val a.property (e a).val (e a).property
      (face_smaller (r:=s) (face_iff.mpr ⟨(he a).1,.inl ⟨h₀,(he a).2⟩⟩) (by omega))
  let e' : ↥(D.tree.ports v) ≃ ↥(E.tree.ports u) :=
    { toFun := fun i => ⟨(e ⟨i.val,(mem_filter.mp i.property).1⟩).val,
        mem_filter.mpr ⟨Subtype.property _,(hh _).2.mp (mem_filter.mp i.property).2⟩⟩
      invFun := fun j =>
        let l : S.ports u := ⟨j.val,(mem_filter.mp j.property).1⟩
        ⟨(e.symm l).val,mem_filter.mpr ⟨(e.symm l).property,(hh (e.symm l)).2.mpr
          (by rw [e.apply_symm_apply];exact (mem_filter.mp j.property).2)⟩⟩
      left_inv := fun i => by apply Subtype.ext; simp
      right_inv := fun i => by apply Subtype.ext; simp }
  cases r with
  | zero =>
    have hdeg : D.tree.degree v = E.tree.degree u := by
      simpa only [Fintype.card_coe,degree] using Fintype.card_congr e'
    exact congrArg (number (A:=ℕ×ℕ)) (Prod.ext (hd.color v u (base h₀).1) hdeg)
  | succ r =>
    apply code_intro (ih r (by omega) h₀) e'
    · intro a
      exact (hh ⟨a.val,(mem_filter.mp a.property).1⟩).1
    intro a
    exact ih r (by omega) (he ⟨a.val,(mem_filter.mp a.property).1⟩).2

theorem branch_match {f : T.V → ℝ≥0∞} {g : S.V → ℝ≥0∞}
    (hf : ∀ x y, X.vertex x = Y.vertex y → f x = g y)
    (h : X.stem r v i = Y.stem r u j) :
    T.branch f (r+1) v i = S.branch g (r+1) u j := by
  have hl := hf _ _ (base (r:=0) (v:=v) (u:=u) (stem_smaller h (Nat.zero_le _))).1
  induction r generalizing v u i j with
  | zero => simp [branch,flip,hl]
  | succ r ih =>
    obtain ⟨_,e,he⟩ := stem_step.mp h
    conv_lhs => rw [branch]
    conv_rhs => rw [branch]
    dsimp only
    rw [hl,← sum_attach,← sum_attach ((S.ports u).erase j)]
    congr 1
    refine Fintype.sum_equiv e _ _ fun a => ih (he a).2 ?_
    exact hf _ _ (base (r:=0) (stem_smaller (he a).2 (Nat.zero_le _))).1

theorem ball_match {f : T.V → ℝ≥0∞} {g : S.V → ℝ≥0∞}
    (hf : ∀ x y, X.vertex x = Y.vertex y → f x = g y)
    (h : X.node r v = Y.node r u) :
    T.ballMass f r v = S.ballMass g r u := by
  have hh := branch_match hf ((off_iff (T.spare_out v) (S.spare_out u)).mpr h)
  simpa only [branch,erase_eq_of_notMem (T.spare_out v),erase_eq_of_notMem (S.spare_out u),
    ballMass,star] using hh

end Ink
theorem match_totals (ht : T.Exact Q) (hs : S.Exact Q) (h : T.code Q.toPaint r v = S.code Q.toPaint r u) :
    T.count r v = S.count r u ∧ T.load r v = S.load r u := by
  have he : (Ink.plain T Q.toPaint).node r v = (Ink.plain S Q.toPaint).node r u := by
    rwa [Ink.plain_node,Ink.plain_node]
  refine ⟨Ink.ball_match (fun _ _ _ => rfl) he,Ink.ball_match (fun x y e => ?_) he⟩
  exact congrArg ENNReal.ofReal ((ht.1 x).symm.trans ((congrArg Q.read e).trans (hs.1 y)))

theorem match_bonus (ht : T.Exact Q) (hs : S.Exact Q) (c : ℝ)
    (h : T.code Q.toPaint r v = S.code Q.toPaint r u) :
    T.localBonus c r v = S.localBonus c r u := by
  obtain ⟨hx,hy⟩ := match_totals ht hs h
  simp only [localBonus,hx,hy]

end
end Bethe.Tree
