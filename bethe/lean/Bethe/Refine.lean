module
public import Bethe.PlanLimit

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

namespace Scope

def plain (P : Paint) : Scope :=
  ⟨P,fun _ => 0,monotone_const,measurable_const,fun _ => 0,measurable_const⟩

def join (D E : Scope) : Scope where
  P := D.P.join E.P
  bin t := D.bin t + E.bin t
  mono := D.mono.add E.mono
  mb := D.mb.add E.mb
  coin t := number (D.coin t,E.coin t)
  mc := meas_discrete number (D.mc.prodMk E.mc)

/-- Refining the priority partition can expose more tosses. A
coarse-view toss must be read only if it was already available. -/
structure Refines (D E : Scope) : Prop where
  paint : ∀ x y, D.P.mark x = D.P.mark y → E.P.mark x = E.P.mark y
  rank : ∀ x y, D.bin x = D.bin y → E.bin x = E.bin y
  coin : ∀ x y, D.coin x = D.coin y → E.coin x = E.coin y

theorem Refines.strict (h : D.Refines E) {x y : ℝ} (he : E.bin x < E.bin y) :
    D.bin x < D.bin y :=
  lt_of_le_of_ne (D.mono (lt_of_not_ge (fun g => (E.mono g).not_gt he)).le)
    (fun g => he.ne (h.rank _ _ g))

theorem Refines.tag (h : D.Refines E) {x y : ℝ} {z z' : Pair} {t : ℝ}
    (he : D.tag (D.bin t) (D.P.mark x) z = D.tag (D.bin t) (D.P.mark y) z') :
    E.tag (E.bin t) (E.P.mark x) z = E.tag (E.bin t) (E.P.mark y) z' := by
  obtain ⟨hm,hc⟩ := Prod.mk.inj (number_inj he)
  obtain ⟨hb,hk⟩ := Prod.mk.inj hc
  refine congrArg number (Prod.ext (h.paint _ _ hm) (Prod.ext (h.rank _ _ hb) ?_))
  dsimp only at hk ⊢
  rw [← h.rank _ _ hb]
  split
  next hl =>
    rw [← hb,ite_eq_left (h.strict hl),ite_eq_left (h.strict hl)] at hk
    exact congrArg (· + 1) (h.coin _ _ (Nat.succ.inj hk))
  rfl

theorem Refines.view (h : D.Refines E) {X : T.Decor} {Y : S.Decor} {v : T.V} {u : S.V}
    (he : D.view X r v i = D.view Y r u j) :
    E.view X r v i = E.view Y r u j := by
  obtain ⟨hb,hc⟩ := D.view_iff.mp he
  refine E.view_iff.mpr ⟨h.rank _ _ hb,Tree.Ink.face_map hc ?_ ?_⟩
  · exact fun _ _ he => h.paint _ _ he
  exact fun v u a b e => h.tag (x:=T.w v a) (y:=S.w u b) (t:=(X.tag _ i).1)
    (z:=X.tag v a) (z':=Y.tag u b) e

theorem ranks (D E : Scope) (x y : ℝ) (h : (D.join E).bin x = (D.join E).bin y) :
    D.bin x = D.bin y ∧ E.bin x = E.bin y := by
  change D.bin x + E.bin x = D.bin y + E.bin y at h
  rcases le_total x y with hxy|hxy <;>
    have h₁ := D.mono hxy <;> have h₂ := E.mono hxy <;> omega

theorem left (D E : Scope) : (D.join E).Refines D :=
  ⟨fun _ _ h => (Prod.mk.inj (number_inj h)).1,fun x y h => (ranks D E x y h).1,
    fun _ _ h => (Prod.mk.inj (number_inj h)).1⟩

theorem right (D E : Scope) : (D.join E).Refines E :=
  ⟨fun _ _ h => (Prod.mk.inj (number_inj h)).2,fun x y h => (ranks D E x y h).2,
    fun _ _ h => (Prod.mk.inj (number_inj h)).2⟩

theorem own_weight {X : T.Decor} {Y : S.Decor} {v : T.V} {u : S.V}
    (h : D.view X r v i = D.view Y r u j) :
    D.P.mark (T.w v i) = D.P.mark (S.w u j) :=
  (Prod.mk.inj (number_inj (Tree.Ink.face_iff.mp h).1)).1

end Scope
end
end Bethe
