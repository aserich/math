module
public import Bethe.BallCode

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


structure Palette extends Paint where
  read : ℕ → ℝ

namespace Tree
variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


variable {S : Tree} {P : Paint} {v : T.V} {u : S.V}

/-- At a fixed finite precision, a common palette can be used to recover
the marks exactly. -/
def Exact (T : Tree) (Q : Palette) :=
  (∀ v, Q.read (Q.mark (T.b v)) = T.b v) ∧ ∀ v i, Q.read (Q.mark (T.w v i)) = T.w v i

theorem Exact.cut {Q : Palette} (h : T.Exact Q) (d : ℕ) : (T.cut d).Exact Q := h

theorem Exact.field_eq {Q : Palette} (h : T.Exact Q) (h' : S.Exact Q)
    (hc : T.code Q.toPaint r v = S.code Q.toPaint r u) : T.b v = S.b u :=
  (h.1 _).symm.trans ((congrArg Q.read (code_base hc).1).trans (h'.1 _))

theorem Exact.weight_eq {Q : Palette} (h : T.Exact Q) (h' : S.Exact Q) {i j : ℕ}
    (hc : Q.mark (T.w v i) = Q.mark (S.w u j)) : T.w v i = S.w u j :=
  (h.2 _ _).symm.trans ((congrArg Q.read hc).trans (h'.2 _ _))

theorem code_intro (h₀ : T.code P r v = S.code P r u) (e : ↥(T.ports v) ≃ ↥(S.ports u))
    (hb : ∀ i, P.mark (T.w v i.val) = P.mark (S.w u (e i).val))
    (h : ∀ i, T.code P r (T.move v i.val) = S.code P r (S.move u (e i).val)) :
    T.code P (r+1) v = S.code P (r+1) u :=
  code_step.mpr ⟨h₀,e,fun i => ⟨hb i,h i⟩⟩

theorem code_cut (d : ℕ) (h : T.code P (r+1) v = S.code P (r+1) u) :
    (T.cut d).code P r v = (S.cut d).code P r u := by
  induction r using Nat.strong_induction_on generalizing T S v u with
  | ind r ih =>
  obtain ⟨h₀,e,he⟩ := code_step.mp h
  have h₁ (i : T.ports v) : T.keep d v i.val ↔ S.keep d u (e i).val := by
    rw [keep,keep,(code_base h₀).2,(code_base (he i).2).2]
  let e' : ↥((T.cut d).ports v) ≃ ↥((S.cut d).ports u) :=
    { toFun := fun i => ⟨(e ⟨i.val,(mem_filter.mp i.property).1⟩).val,
        mem_filter.mpr ⟨Subtype.property _,(h₁ _).mp (mem_filter.mp i.property).2⟩⟩
      invFun := fun j =>
        let l : S.ports u := ⟨j.val,(mem_filter.mp j.property).1⟩
        ⟨(e.symm l).val,mem_filter.mpr ⟨(e.symm l).property,(h₁ (e.symm l)).mpr
          (by rw [e.apply_symm_apply];exact (mem_filter.mp j.property).2)⟩⟩
      left_inv := fun i => by apply Subtype.ext; simp
      right_inv := fun i => by apply Subtype.ext; simp }
  cases r with
  | zero =>
    have hdeg : (T.cut d).degree v = (S.cut d).degree u := by
      simpa only [Fintype.card_coe,degree] using Fintype.card_congr e'
    exact congrArg (number (A:=ℕ×ℕ)) (Prod.ext (code_base h₀).1 hdeg)
  | succ r =>
    have H : T.code P (r+1) v = S.code P (r+1) u := h₀
    apply code_intro (ih r (by omega) H) e'
    · intro i
      exact (he ⟨i.val,(mem_filter.mp i.property).1⟩).1
    intro i
    exact ih r (by omega) (he ⟨i.val,(mem_filter.mp i.property).1⟩).2

end Tree
end
end Bethe
