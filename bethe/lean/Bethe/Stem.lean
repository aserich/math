module
public import Bethe.Ink

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


theorem bag_val {A : Type} (s : Finset ℕ) (f : ℕ → A) :
    (bag fun i : s => f i.val) = s.val.map f := by
  change s.val.attach.map (f ∘ Subtype.val) = _
  rw [← Multiset.map_map,Multiset.attach_map_val]

theorem bag_erase {A : Type} (s t : Finset ℕ) (f g : ℕ → A) (i j : ℕ)
    (hi : i ∈ s ↔ j ∈ t) (he : i ∈ s → f i = g j) :
    ((bag fun a : s.erase i => f a.val) = bag fun a : t.erase j => g a.val) ↔
      ((bag fun a : s => f a.val) = bag fun a : t => g a.val) := by
  by_cases h : i ∈ s
  · have h₁ : s.val.map f = f i ::ₘ (s.erase i).val.map f := by
      rw [erase_val,← Multiset.map_cons,Multiset.cons_erase h]
    have h₂ : t.val.map g = g j ::ₘ (t.erase j).val.map g := by
      rw [erase_val,← Multiset.map_cons,Multiset.cons_erase (hi.mp h)]
    simp only [bag_val,h₁,h₂,he h,Multiset.cons_inj_right]
  rw [erase_eq_of_notMem h,erase_eq_of_notMem (mt hi.mpr h)]

namespace Tree.Ink
variable {T S : Tree} {X : T.Ink} {Y : S.Ink} {r s : ℕ}
    {v : T.V} {u : S.V} {i j : ℕ}

def stem (X : T.Ink) : ℕ → T.V → ℕ → ℕ
  | 0, v, _ => X.node 0 v
  | r+1, v, i => number (stem X r v i,bag fun a : (T.ports v).erase i =>
      (X.edge v a.val,stem X r (T.move v a.val) (T.back v a.val)))

theorem stem_step : X.stem (r+1) v i = Y.stem (r+1) u j ↔
    X.stem r v i = Y.stem r u j ∧
    ∃ e : ↥((T.ports v).erase i) ≃ ↥((S.ports u).erase j), ∀ a,
      X.edge v a.val = Y.edge u (e a).val ∧
      X.stem r (T.move v a.val) (T.back v a.val) =
        Y.stem r (S.move u (e a).val) (S.back u (e a).val) := by
  rw [stem,stem,number_inj.eq_iff,Prod.mk.injEq,bag_equiv]
  simp only [Prod.mk.injEq]

theorem stem_smaller (h : X.stem s v i = Y.stem s u j) (hr : r ≤ s) :
    X.stem r v i = Y.stem r u j := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih (stem_step.mp h).1

def Back (X : T.Ink) (Y : S.Ink) (r : ℕ) (v : T.V) (u : S.V) (i j : ℕ) :=
  (i ∈ T.ports v ↔ j ∈ S.ports u) ∧ (i ∈ T.ports v →
    X.edge v i = Y.edge u j ∧ X.node r (T.move v i) = Y.node r (S.move u j))

theorem Back.next (hi : i ∈ T.ports v) (hj : j ∈ S.ports u)
    (he : X.edge v i = Y.edge u j) (hx : X.node r v = Y.node r u) :
    Back X Y r (T.move v i) (S.move u j) (T.back v i) (S.back u j) := by
  refine ⟨iff_of_true (T.incidence _ _ hi) (S.incidence _ _ hj),fun _ => ?_⟩
  exact ⟨(X.reverse _ _ hi).trans (he.trans (Y.reverse _ _ hj).symm),
    by rw [T.reverse _ _ hi,S.reverse _ _ hj,hx]⟩

theorem Back.smaller (h : Back X Y s v u i j) (hr : r ≤ s) : Back X Y r v u i j :=
  ⟨h.1,fun e => ⟨(h.2 e).1,Ink.smaller (h.2 e).2 hr⟩⟩

theorem Back.equiv (h : Back X Y r v u i j) :
    X.node (r+1) v = Y.node (r+1) u ↔ X.node r v = Y.node r u ∧
      ∃ e : ↥((T.ports v).erase i) ≃ ↥((S.ports u).erase j), ∀ a,
        X.edge v a.val = Y.edge u (e a).val ∧
        X.node r (T.move v a.val) = Y.node r (S.move u (e a).val) := by
  rw [node,node,number_inj.eq_iff,Prod.mk.injEq,
    ← bag_erase _ _ (fun k => (X.edge v k,X.node r (T.move v k)))
      (fun k => (Y.edge u k,Y.node r (S.move u k))) i j h.1
        (fun hi => Prod.ext (h.2 hi).1 (h.2 hi).2),bag_equiv]
  simp only [Prod.mk.injEq]

theorem stem_iff (hb : Back X Y (r-1) v u i j) :
    X.stem r v i = Y.stem r u j ↔ X.node r v = Y.node r u := by
  induction r generalizing v u i j with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_sub_cancel] at hb
    rw [stem_step,hb.equiv,ih (hb.smaller (Nat.sub_le _ _))]
    apply and_congr_right
    intro hx
    apply exists_congr
    intro e
    apply forall_congr'
    intro a
    exact and_congr_right fun h => ih (Back.next (mem_erase.mp a.property).2
      (mem_erase.mp (e a).property).2 h (smaller hx (Nat.sub_le _ _)))

theorem off_iff (hi : i ∉ T.ports v) (hj : j ∉ S.ports u) :
    X.stem r v i = Y.stem r u j ↔ X.node r v = Y.node r u :=
  stem_iff ⟨iff_of_false hi hj,fun h => (hi h).elim⟩

end Tree.Ink
end
end Bethe
