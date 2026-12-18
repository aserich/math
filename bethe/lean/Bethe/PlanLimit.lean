module
public import Bethe.RepaintScore

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {c W δ ε a L : ℝ} {d r s k i j : ℕ} {P A : Paint} {Q : Palette} {T : Tree}
    {x y : T.V × Ω} (R : Boost W δ)

def Paint.blank : Paint :=
  ⟨fun _ => 0,measurable_const,Set.finite_range_const⟩

theorem Plan.agrees.upper {B : Plan} {F : T.Decision} (h : B.agrees F)
    (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hf : F.finiteScore) (hk : 0 < k) :
    F.short c k ≤ T.bethe c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let a := (ε/2)/((d:ℝ)+1)
  have ha : 0 < a := by unfold a;positivity
  obtain ⟨δ,R,A,Q,L,hδ,hda,he,h0,hq,hb⟩ := Tree.round_for B.D.P hc hW hd (half_pos hε) ha
  have hd' := (le_div_iff₀' (by positivity : 0 < (d:ℝ)+1)).mp hda
  have hu : F.short c k ≤ (B.repaint A).score (T.boost R) c k + (d+1:ℝ)*δ := by
    rw [Plan.score_eq _ hq hc]
    exact compare_int (F.returns_int hc hW hf k)
      ((B.repaint A).point_int hq hc k) (B.point_up R F hW hd hc hδ he h k)
  linarith only [hu,hq.score_upper hc h0 (B.repaint A) hk,(abs_le.mp hb).1,hd']

theorem Tree.plan_lower (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (hε : 0 < ε) :
    ∃ (B : Plan) (k : ℕ) (a : ℝ) (ha : 0 < a), 0 < k ∧
      T.bethe c ≤ (B.use T ha).short c k + ε := by
  let a := (ε/3)/((d:ℝ)+1)
  have ha : 0 < a := by unfold a;positivity
  have hd' : ((d:ℝ)+1)*a = ε/3 := mul_div_cancel₀ _ (by positivity)
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨δ,R,A,Q,L,_,hda,_,h0,hq,hb⟩ :=
    round_for Paint.blank hc hW hd hε' (lt_min ha (mul_pos ha ha))
  obtain ⟨B,k,hk,hl⟩ := hq.score_lower hc h0 hε'
  let C := B.back R
  refine ⟨C,k,a,ha,hk,?_⟩
  have hu : B.score (T.boost R) c k ≤ (C.use T ha).short c k + ((d:ℝ)+1)*a := by
    rw [B.score_eq hq hc]
    exact compare_int (B.point_int hq hc k) ((C.use T ha).returns_int hc hW (C.use_int ha hW hd) k)
      (B.point_down R hW hd hc ha (le_min_iff.mp hda).1 (le_min_iff.mp hda).2 k)
  linarith only [hu,hl,hd',(abs_le.mp hb).2]

end
end Bethe
