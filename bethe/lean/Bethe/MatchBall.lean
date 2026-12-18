module
public import Bethe.ChangeLaw

@[expose] public section
namespace Bethe.Tree.Ball
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {v : T.V} {u : S.V} {a b : Option ℕ}
  {R R' : ℝ → ℝ → Prop} {P : Paint} {r k : ℕ} {W δ ε : ℝ}

/-- Comparison of ordinary rooted balls. At depth zero only the vertex
mark is seen. At each subsequent level the port bijection must match the
two parents when present. Only non-parent branches are explored. -/
def Match (R : ℝ → ℝ → Prop) : ℕ → T.V → S.V → Option ℕ → Option ℕ → Prop
  | 0,v,u,_,_ => R (T.b v) (S.b u)
  | r+1,v,u,a,b => R (T.b v) (S.b u) ∧ ∃ e : ↥(T.ports v) ≃ ↥(S.ports u), ∀ i,
      (a = some i.val ↔ b = some (e i).val) ∧ (a ≠ some i.val →
        R (T.w v i.val) (S.w u (e i).val) ∧
        Match R r (T.move v i.val) (S.move u (e i).val)
          (some (T.back v i.val)) (some (S.back u (e i).val)))

def Close (r : ℕ) (δ : ℝ) (v : T.V) (u : S.V) :=
  Match (fun x y => |x-y| < δ) r v u none none

theorem Match.base (h : Match R r v u a b) : R (T.b v) (S.b u) := by
  cases r
  · exact h
  exact h.1

theorem Match.drop (h : Match R (r+1) v u a b) : Match R r v u a b := by
  induction r generalizing v u a b with
  | zero => exact h.base
  | succ r ih =>
    obtain ⟨hb,e,he⟩ := h
    exact ⟨hb,e,fun i => ⟨(he i).1,fun k =>
      ⟨((he i).2 k).1,ih ((he i).2 k).2⟩⟩⟩

theorem Match.symm (h : Match R r v u a b) (hs : ∀ x y, R x y → R' y x) :
    Match R' r u v b a := by
  induction r generalizing v u a b with
  | zero => exact hs _ _ h
  | succ r ih =>
    obtain ⟨hb,e,he⟩ := h
    refine ⟨hs _ _ hb,e.symm,fun j => ?_⟩
    have hj := he (e.symm j)
    rw [e.apply_symm_apply] at hj
    exact ⟨hj.1.symm,fun k => ⟨hs _ _ (hj.2 (mt hj.1.mp k)).1,
      ih (hj.2 (mt hj.1.mp k)).2⟩⟩

theorem Close.symm (h : Close r δ v u) : Close r δ u v :=
  Match.symm h fun _ _ he => (abs_sub_comm ..).trans_lt he

/-- All-walk comparison, including the remaining degree at the last
level. This is the intermediate recursion used for discrete tests. -/
def Alike (R : ℝ → ℝ → Prop) : ℕ → T.V → S.V → Prop
  | 0,v,u => R (T.b v) (S.b u) ∧ T.degree v = S.degree u
  | r+1,v,u => Alike R r v u ∧ ∃ e : ↥(T.ports v) ≃ ↥(S.ports u), ∀ i,
      R (T.w v i.val) (S.w u (e i).val) ∧ Alike R r (T.move v i.val) (S.move u (e i).val)

theorem Alike.trim (h : Alike R r v u) (hk : k ≤ r) : Alike R k v u := by
  induction hk with
  | refl => exact h
  | step h' ih => exact ih h.1

theorem Alike.base (h : Alike R r v u) : R (T.b v) (S.b u) :=
  (h.trim (Nat.zero_le _)).1

def Anchor (R : ℝ → ℝ → Prop) (r : ℕ) (v : T.V) (u : S.V) (a b : Option ℕ) :=
  ∀ i ∈ T.ports v, ∀ j ∈ S.ports u, a = some i → b = some j → ∀ k, k < r →
    R (T.w v i) (S.w u j) ∧ Alike R k (T.move v i) (S.move u j)

theorem Match.alike (h : Match R (r+1) v u a b) (ha : Anchor R r v u a b) :
    Alike R r v u := by
  induction r generalizing v u a b with
  | zero =>
    obtain ⟨h,e,_⟩ := h
    exact ⟨h,by simpa [degree] using Fintype.card_congr e⟩
  | succ r ih =>
    have hp := ih h.drop (fun i hi j hj hi' hj' k hk =>
      ha i hi j hj hi' hj' k (Nat.lt_succ_of_lt hk))
    obtain ⟨_,e,he⟩ := h
    refine ⟨hp,e,fun i => ?_⟩
    by_cases h : a = some i.val
    · exact ha _ i.property _ (e i).property h ((he i).1.mp h) r (Nat.lt_succ_self _)
    obtain ⟨hw,hd⟩ := (he i).2 h
    refine ⟨hw,ih hd ?_⟩
    rintro l _ n _ hl hn k hk
    cases Option.some.inj hl
    cases Option.some.inj hn
    rw [T.reverse _ _ i.property,S.reverse _ _ (e i).property,
        T.same _ _ i.property,S.same _ _ (e i).property]
    exact ⟨hw,hp.trim hk.le⟩

theorem Close.alike (h : Close (r+1) δ v u) :
    Alike (fun x y => |x-y| < δ) r v u :=
  Match.alike h (by simp [Anchor])

def colored (P : Paint) (x y : ℝ) := P.mark x = P.mark y

theorem alike_iff : Alike (colored P) r v u ↔ T.code P r v = S.code P r u := by
  induction r generalizing v u with
  | zero => simp [Alike,code,number_inj.eq_iff,colored]
  | succ r ih => simp only [Alike,ih,code_step,colored]

end
end Bethe.Tree.Ball
