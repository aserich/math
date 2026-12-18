module
public import Bethe.CompactScore

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Labels
variable {I : Type} [Fintype I]

def pairUp (w : Sample I) (i : I) := (w.1 i,w.2 i)
def splitUp (z : I → Pair) : Sample I := (fun i => (z i).1,fun i => (z i).2)

theorem split_preserves (I : Type) [Fintype I] :
    MeasurePreserving splitUp (Measure.pi (fun _ : I => labelLaw)) (labels I) :=
  measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => unitLaw) (fun _ => unitLaw)

omit [Fintype I] in
theorem pair_meas : Measurable (pairUp (I:=I)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)
end Labels

theorem bool_draw (p : Dist Bool) (x : ℝ) : p.draw x = true ↔ x ≤ p true := by
  have hh := p.draw_event x true
  have ht : p.tail true = p true := by simp [Dist.tail,Dist.E]
  rw [show (true ≤ p.draw x) ↔ p.draw x = true by cases p.draw x <;> decide] at hh
  simpa [ht,show (⊥ : Bool) = false from rfl] using hh

namespace Model
open Graph Labels
variable {G : Graph} (M : Model G) (D : Scope) (B : Plan)
    {r k s : ℕ} {v u : G.V} {e f : G.E} {a : G.Dart} {w z : Sample G.E}


def sceneAt (w : Sample G.E) (n : ℕ) := D.scene (M.tags (pairUp w)) n
def viewAt (r : ℕ) (w : Sample G.E) (e : G.E) :=
  M.signal (M.sceneAt D w (D.bin (w.1 e))) r e

theorem scene_shade (w : Sample G.E) (n : ℕ) (e : G.E) :
    M.shade (M.sceneAt D w n) e = D.tag n (D.P.mark (M.w e)) (pairUp w e) := by
  change D.tag n (D.P.mark (M.portWeight (number (e,true))))
    (portTag (pairUp w) (number (e,true))) = _
  rw [portWeight_num,portTag_num]

theorem view_dart (r : ℕ) (w : Sample G.E) (a : G.Dart) :
    D.view (M.tags (pairUp w)) r (G.src a) (number a) = M.viewAt D r w a.1 := by
  unfold Scope.view
  change (M.sceneAt D w (D.bin (portTag (pairUp w) (number a)).1)).face _ _ _ = _
  rw [portTag_num,M.signal_dart];rfl

theorem scene_node_meas (n r : ℕ) (v : G.V) :
    Measurable fun w => (M.sceneAt D w n).node r v := by
  induction r generalizing v with
  | zero => exact measurable_const (a:=number (D.P.mark (M.b v),M.unroll.degree v))
  | succ r ih =>
    simp only [Tree.Ink.node]
    refine meas_bag (F:=fun _ => G.portSet v)
      (f:=fun w i => ((M.sceneAt D w n).edge v i,
        (M.sceneAt D w n).node r (G.stepTo v i))) measurable_const (ih v) ?_
    intro i
    exact ((D.tag_meas n).comp (measurable_const.prodMk
      ((M.tags_meas v i).comp pair_meas))).prodMk (ih _)

theorem viewAt_meas (r : ℕ) (e : G.E) : Measurable (fun w => M.viewAt D r w e) := by
  refine meas_select (f:=fun w n => M.signal (M.sceneAt D w n) r e) ?_
    (D.mb.comp ((measurable_pi_apply e).comp measurable_fst))
  intro n
  simp only [signal_def,scene_shade]
  have hl := M.scene_node_meas D n r (G.left e)
  have hr := M.scene_node_meas D n r (G.right e)
  exact meas_discrete number (((D.tag_meas n).comp (measurable_const.prodMk
    ((measurable_pi_apply e).comp pair_meas))).prodMk ((hl.min hr).prodMk (hl.max hr)))

theorem view_earlier (r : ℕ) (e : G.E) (t x y : G.E → ℝ)
    (h : ∀ i, t i < t e → x i = y i) :
    M.viewAt D r (t,x) e = M.viewAt D r (t,y) e := by
  change M.signal (M.sceneAt D (t,x) (D.bin (t e))) r e =
    M.signal (M.sceneAt D (t,y) (D.bin (t e))) r e
  have ha : M.aligns D.P r e e (Equiv.refl _) := rfl
  refine ha.map (fun _ _ h => h) ?_
  intro a _ _
  rw [scene_shade,scene_shade]
  dsimp only [pairUp,Scope.tag,Equiv.refl_apply]
  by_cases hh : D.bin (t a) < D.bin (t e)
  · rw [h a (D.mono.reflect_lt hh)]
  rw [ite_eq_right hh,ite_eq_right hh]

def byView : Policy G.E Bool where
  p w e := coin (B.f (M.viewAt B.D B.r w e)) (B.unit _)
  meas e x := meas_discrete (fun i => mass (B.f i) x) (M.viewAt_meas B.D B.r e)
  earlier e t x y h := by rw [M.view_earlier _ _ _ _ _ _ h]

theorem view_prob (w : Sample G.E) (a : G.Dart) :
    B.prob (M.tags (pairUp w)) (G.src a) (number a) = (M.byView B).p w a.1 true := by
  erw [Plan.prob,M.view_dart];rfl

theorem view_fired (w : Sample G.E) (a : G.Dart) :
    B.fired (M.tags (pairUp w)) (G.src a) (number a) ↔
      a.1 ∈ active ((M.byView B).output w) := by
  erw [Plan.fired,M.view_prob,mem_active,Policy.output,bool_draw]
  change (portTag (pairUp w) (number a)).2 ≤ _ ↔ _
  rw [portTag_num];rfl

end Model
end
end Bethe
