module
public import Bethe.MatchBall

@[expose] public section
namespace Bethe.Tree.Ball
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {v : T.V} {u : S.V} {a b : Option ℕ}
  {R R' : ℝ → ℝ → Prop} {P : Paint} {r k : ℕ} {W δ ε : ℝ}

theorem pin_pair {I J A : Type} (f : I → A) (g : J → A) (e : I ≃ J) (i : I) (j : J)
    (he : ∀ a, f a = g (e a)) (h : f i = g j) :
    ∃ e' : I ≃ J, e' i = j ∧ ∀ a, f a = g (e' a) := by
  refine ⟨e.trans (Equiv.swap (e i) j),by simp,fun x => ?_⟩
  rw [he,Equiv.trans_apply,Equiv.swap_apply_def]
  have h' := (he i).symm.trans h
  split_ifs with h₁ h₂
  · rw [h₁,h']
  · rw [h₂,h']
  rfl

def face (P : Paint) (r : ℕ) (v : T.V) (i : ↥(T.ports v)) :=
  (P.mark (T.w v i.val), T.code P r (T.move v i.val))

def Linked (P : Paint) (r : ℕ) (v : T.V) (u : S.V) (a b : Option ℕ) :=
  (a = none ∧ b = none) ∨ ∃ (i : ↥(T.ports v)) (j : ↥(S.ports u)),
    a = some i.val ∧ b = some j.val ∧ ∀ k, k < r → face P k v i = face P k u j

theorem prescribed (h : T.code P (r+1) v = S.code P (r+1) u)
    (ha : Linked P (r+1) v u a b) :
    ∃ e : ↥(T.ports v) ≃ ↥(S.ports u), ∀ i, (a = some i.val ↔ b = some (e i).val) ∧
      face P r v i = face P r u (e i) := by
  obtain ⟨e,he⟩ := (code_step.mp h).2
  have hh (i : ↥(T.ports v)) : face P r v i = face P r u (e i) :=
    Prod.ext (he i).1 (he i).2
  rcases ha with ⟨rfl,rfl⟩|⟨i,j,rfl,rfl,hj⟩
  · exact ⟨e,fun i => ⟨by simp,hh i⟩⟩
  obtain ⟨e',h',h''⟩ := pin_pair _ _ e i j hh (hj r (Nat.lt_succ_self _))
  refine ⟨e',fun k => ⟨?_,h'' k⟩⟩
  rw [← h',Option.some.injEq,Option.some.injEq,← Subtype.ext_iff,← Subtype.ext_iff]
  exact e'.injective.eq_iff.symm

/-- An equal refinement code really matches *nonbacktracking* balls.
The swap in prescribed is needed when several branches have identical
colors, since the incoming port has to be paired with the incoming port. -/
theorem match_code (h : T.code P r v = S.code P r u) (ha : Linked P r v u a b) :
    Match (colored P) r v u a b := by
  induction r generalizing v u a b with
  | zero => exact (code_base h).1
  | succ r ih =>
    obtain ⟨e,he⟩ := prescribed h ha
    refine ⟨(code_base h).1,e,fun i => ⟨(he i).1,fun _ => ?_⟩⟩
    obtain ⟨hw,hc⟩ := Prod.mk.inj (he i).2
    refine ⟨hw,ih hc (.inr ⟨⟨_,T.incidence _ _ i.property⟩,
      ⟨_,S.incidence _ _ (e i).property⟩,rfl,rfl,fun k hk => ?_⟩)⟩
    simp only [face,T.same _ _ i.property,S.same _ _ (e i).property,
      T.reverse _ _ i.property,S.reverse _ _ (e i).property]
    exact Prod.ext hw (code_mono h (Nat.le_succ_of_le hk.le))

theorem Match.monotone (h : Match R r v u a b) (hT : T.Bounded W) (hS : S.Bounded W)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) W, ∀ y ∈ Set.Icc (0:ℝ) W, R x y → R' x y) :
    Match R' r v u a b := by
  induction r generalizing v u a b with
  | zero => exact hm _ ⟨T.hb _,hT.2.1 _⟩ _ ⟨S.hb _,hS.2.1 _⟩ h
  | succ r ih =>
    obtain ⟨hb,e,he⟩ := h
    refine ⟨hm _ ⟨T.hb _,hT.2.1 _⟩ _ ⟨S.hb _,hS.2.1 _⟩ hb,e,fun i => ?_⟩
    exact ⟨(he i).1,fun h => ⟨hm _ ⟨T.hw _ _,hT.2.2 _ _⟩ _ ⟨S.hw _ _,hS.2.2 _ _⟩
      ((he i).2 h).1,ih ((he i).2 h).2⟩⟩

theorem close_of_code (h : T.code P r v = S.code P r u) (hp : P.Fine W δ)
    (hT : T.Bounded W) (hS : S.Bounded W) : Close r δ v u :=
  (match_code h (.inl ⟨rfl,rfl⟩)).monotone hT hS hp

end
end Bethe.Tree.Ball
