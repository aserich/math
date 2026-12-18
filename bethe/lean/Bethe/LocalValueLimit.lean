module
public import Bethe.Observation

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {P : Paint} {U : ℕ → Tree} {c W δ ε s t : ℝ} {d r : ℕ} {Q : Palette}
    {v : T.V} {u : S.V}


theorem Observes.cut (h : T.Observes U P) (d : ℕ) :
    (T.cut d).Observes (fun n => (U n).cut d) P := by
  intro r f hf
  exact h.integral (H:=fun _ => True) trivial (fun _ => trivial) (r+1)
    (fun S _ u => f ((S.cut d).code P r u)) (fun _ _ _ => hf _)
    (fun _ _ _ _ _ _ e => congrArg f (code_cut d e))

theorem Local.cut (h : T.Local U W) (d : ℕ) :
    (T.cut d).Local (fun n => (U n).cut d) W := by
  intro δ hδ
  obtain ⟨P,hP,hh⟩ := h δ hδ
  exact ⟨P,hP,hh.cut d⟩

theorem Scheme.tendsto (D : Scheme c W d ε) (hc : 0 < c)
    (hW : T.Bounded W) (hd : T.Cap d) (hu : ∀ n, (U n).Bounded W)
    (hv : ∀ n, (U n).Cap d) (hm : Q.Mesh W D.δ) (ho : T.Observes U Q.toPaint) :
    Tendsto (fun n => D.A.avg ((U n).snap hm) D.N) atTop (𝓝 (D.A.avg (T.snap hm) D.N)) := by
  refine Tendsto.div_const (tendsto_finsetSum _ (fun i _ => ?_)) _
  refine ho.integral (H:=fun S => S.Bounded W ∧ S.Cap d) ⟨hW,hd⟩ (fun n => ⟨hu n,hv n⟩) (i+1)
    (fun S _ => D.A.earn (S.snap hm) i) (C:=D.A.bound d W)
    (fun S h => D.A.earn_abs hc (S.snap_bounded hm) h.2 i) ?_
  intro S R h h' v u he
  apply D.A.earn_match (snap_exact h.1 hm) (snap_exact h'.1 hm)
  rwa [snap_code h.1 hm,snap_code h'.1 hm]

theorem Local.best (h : T.Local U W) (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (hu : ∀ n, (U n).Bounded W) (hv : ∀ n, (U n).Cap d) :
    Tendsto (fun n => (U n).best c) atTop (𝓝 (T.best c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha : 0 < ε/6 := by positivity
  obtain ⟨D⟩ := scheme_exists hc W d ha
  obtain ⟨P,hP,ho⟩ := h _ D.level.pos
  obtain ⟨Q,rfl,hm⟩ := hP.extend hW.1
  have hh := D.tendsto hc hW hd hu hv hm ho
  have he := abs_le.mp (D.score hc hW hd ha hm)
  filter_upwards [Metric.tendsto_nhds.mp hh _ ha] with n hn
  have h' := abs_le.mp (D.score hc (hu n) (hv n) ha hm)
  rw [Real.dist_eq,abs_lt] at hn ⊢
  constructor <;> linarith only [he.1,he.2,h'.1,h'.2,hn.1,hn.2,hε]

theorem Local.best_cut (h : T.Local U W) (hc : 0 < c) (hW : T.Bounded W)
    (hu : ∀ n, (U n).Bounded W) (d : ℕ) :
    Tendsto (fun n => ((U n).cut d).best c) atTop (𝓝 ((T.cut d).best c)) :=
  (h.cut d).best hc (T.cut_bounded hW d) (T.cut_cap d) (fun n => (U n).cut_bounded (hu n) d)
    (fun n => (U n).cut_cap d)

theorem Same.best_cut (h : T.Same S) (hc : 0 < c) (hW : T.Bounded W)
    (hs : S.Bounded W) (d : ℕ) : (T.cut d).best c = (S.cut d).best c :=
  tendsto_nhds_unique ((h.local_const W).best_cut hc hW (fun _ => hs) d) tendsto_const_nhds

theorem local_approx (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hε : 0 < ε) :
    ∃ P r x, T.Trial c x ∧ T.Known P r x ∧ T.best c - ε < T.value c x := by
  have ha : 0 < ε/4 := by positivity
  obtain ⟨D⟩ := scheme_exists hc W d ha
  obtain ⟨P,hP⟩ := fine_exists W D.level.pos
  obtain ⟨Q,_,hm⟩ := hP.extend hW.1
  obtain ⟨x,hx,hg,hl⟩ := D.local_trial hc hW hd ha hm
  exact ⟨_,_,_,hx,hg,by linarith only [hl]⟩

end
end Bethe.Tree
