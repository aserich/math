module
public import Bethe.PatternTree

@[expose] public section
namespace Bethe.CM.Pattern
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {r : ℕ} (A : Pattern r)

def plug (e : A.Link) : Fin (A.deg (A.fromNode e)) := ⟨_,A.plug_lt e⟩
def socket (e : A.Link) : Fin (A.deg e.val) := ⟨_,A.socket_lt e⟩

/-- Two drawings can have different port names. The prescribed incidences
include the reverse port, so backtracking walks agree as well. -/
structure Drawing (P : Paint) (T : Tree) where
  vertex : A.Node → T.V
  ports : ∀ v, Fin (A.deg v) ≃ ↥(T.ports (vertex v))
  field : ∀ v, P.mark (T.b (vertex v)) = (A.info v).site
  step : ∀ e : A.Link, T.move (vertex (A.fromNode e)) (ports _ (A.plug e)).val = vertex e.val
  reverse : ∀ e : A.Link, T.back (vertex (A.fromNode e)) (ports _ (A.plug e)).val =
    (ports _ (A.socket e)).val
  bond : ∀ e : A.Link, P.mark (T.w (vertex (A.fromNode e)) (ports _ (A.plug e)).val) =
    (A.info e.val).bond

namespace Drawing
variable {A} {P : Paint} {T S : Tree} (F : A.Drawing P T) (G : A.Drawing P S)

def visit (v : A.Node) (i : Fin (A.deg v)) := T.move (F.vertex v) (F.ports v i).val
def tint (v : A.Node) (i : Fin (A.deg v)) := P.mark (T.w (F.vertex v) (F.ports v i).val)

theorem reverse_step (e : A.Link) : F.visit e.val (A.socket e) = F.vertex (A.fromNode e) := by
  rw [visit,← F.reverse,← F.step]
  exact T.reverse _ _ (F.ports _ _).property

theorem reverse_bond (e : A.Link) : F.tint e.val (A.socket e) = (A.info e.val).bond := by
  rw [tint,← F.reverse,← F.step,T.same _ _ (F.ports _ (A.plug e)).property]
  exact F.bond e

theorem degree (v : A.Node) : T.degree (F.vertex v) = A.deg v := by
  simpa only [Tree.degree,Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr (F.ports v)).symm

theorem neighbors (v : A.Node) (i : Fin (A.deg v)) (h : depth v.val < r) :
    F.tint v i = G.tint v i ∧
    ∃ u : A.Node, depth u.val ≤ depth v.val + 1 ∧ F.visit v i = F.vertex u ∧
      G.visit v i = G.vertex u := by
  rcases A.incident h i.isLt with ⟨e,he,hi⟩|⟨e,he,hi⟩
  · subst v
    have hh : i = A.socket e := Fin.ext hi.symm
    rw [hh]
    have hd := A.deeper e
    exact ⟨(F.reverse_bond e).trans (G.reverse_bond e).symm,A.fromNode e,by omega,
      F.reverse_step e,G.reverse_step e⟩
  subst v
  have hh : i = A.plug e := Fin.ext hi.symm
  rw [hh]
  exact ⟨(F.bond e).trans (G.bond e).symm,e.val,(A.deeper e).ge,F.step e,G.step e⟩

theorem code (v : A.Node) (k : ℕ) (h : depth v.val + k ≤ r) :
    T.code P k (F.vertex v) = S.code P k (G.vertex v) := by
  induction k generalizing v with
  | zero => rw [Tree.code,Tree.code,F.degree,G.degree,F.field,G.field]
  | succ k ih =>
    refine Tree.code_intro (ih _ (by omega)) ((F.ports v).symm.trans (G.ports v)) ?_ ?_
    · intro p
      obtain ⟨i,rfl⟩ := (F.ports v).surjective p
      rw [Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (F.neighbors G v i (by omega)).1
    intro p
    obtain ⟨i,rfl⟩ := (F.ports v).surjective p
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    obtain ⟨u,hu,hu₁,hu₂⟩ := (F.neighbors G v i (by omega)).2
    change T.code P k (F.visit v i) = S.code P k (G.visit v i)
    rw [hu₁,hu₂]
    exact ih _ (by omega)

end Drawing
end
end Bethe.CM.Pattern
