module
public import Bethe.ChangeLaw

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {P : Paint} {U : ℕ → Tree} {c W δ ε s t : ℝ} {d r : ℕ} {Q : Palette}
    {v : T.V} {u : S.V}


theorem Trial.utility_abs {x : T.V → ℝ} (hx : T.Trial c x) (hc : 0 < c)
    (hW : T.Bounded W) (hd : T.Cap d) (v : T.V) :
    |T.utility c x v| ≤ log 2 + W + |log c| + d*W/2 := by
  refine (abs_add_le _ _).trans (add_le_add (hx.vertex_abs hc hW v) ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact (T.star_bound (f:=T.edge c x) (fun i _ => hx.edge_abs hc hW v i)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) hW.1)

namespace Rule
variable (F : Rule c)

theorem snap_match (hm : Q.Mesh W δ)
    (he : T.code (F.P.join Q.toPaint) (F.r+1) v = S.code (F.P.join Q.toPaint) (F.r+1) u) :
    (T.snap hm).utility c (F.run T) v = (S.snap hm).utility c (F.run S) u := by
  have e := F.agree (code_step.mp (left_code he)).1
  have hb : (T.snap hm).b v = (S.snap hm).b u := congrArg Q.read (code_base (right_code he)).1
  have he' : (T.snap hm).star ((T.snap hm).edge c (F.run T)) v =
      (S.snap hm).star ((S.snap hm).edge c (F.run S)) u := by
    refine star_match (T:=T) (S:=S) (f:=fun x i => (T.snap hm).edge c (F.run T) x i)
      (g:=fun x i => (S.snap hm).edge c (F.run S) x i) he ?_
    intro i _ j _ hw h
    have h' : (T.snap hm).w v i = (S.snap hm).w u j :=
      congrArg Q.read (Prod.mk.inj (number_inj hw)).2
    change K c ((T.snap hm).w v i) (F.run T v) (F.run T (T.move v i)) =
      K c ((S.snap hm).w u j) (F.run S u) (F.run S (S.move u j))
    rw [h',e,F.agree (left_code h)]
  unfold utility vertex
  rw [he',hb,e]

theorem same_snap (hc : 0 < c) (hd : T.Cap d) (hd' : S.Cap d) (h : T.Same S) (hm : Q.Mesh W δ) :
    (T.snap hm).value c (F.run T) = (S.snap hm).value c (F.run S) := by
  refine h.integral (H:=fun T => T.Cap d) hd hd' (F.P.join Q.toPaint) (F.r+1)
    (fun T _ => (T.snap hm).utility c (F.run T))
    (C:=log 2+W+|log c|+d*W/2) ?_ (fun _ _ _ _ _ _ e => F.snap_match hm e)
  intro R hr v
  have hrt : (R.snap hm).Trial c (F.run R) := ⟨(F.trial R).meas,F.ok R⟩
  exact hrt.utility_abs hc (R.snap_bounded hm) hr v

theorem same_value (hc : 0 < c) (hW : T.Bounded W) (hs : S.Bounded W)
    (hd : T.Cap d) (hd' : S.Cap d) (h : T.Same S) :
    T.value c (F.run T) = S.value c (F.run S) := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add (fun ε hε => ?_)) (abs_nonneg _)
  have ha : 0 < ε/2 := by positivity
  obtain ⟨δ,hl⟩ := scale hc W (show 0 < ε/2/((d:ℝ)+1) by positivity)
  obtain ⟨P,hP⟩ := fine_exists W hl.pos
  obtain ⟨Q,_,hm⟩ := hP.extend hW.1
  have h1 := value_snap hc hW hd ha hl hm (F.trial T) (F.trial T)
    (fun v => by rw [sub_self,abs_zero];exact hl.pos)
  have h2 := value_snap hc hs hd' ha hl hm (F.trial S) (F.trial S)
    (fun v => by rw [sub_self,abs_zero];exact hl.pos)
  rw [F.same_snap hc hd hd' h hm] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

end Rule
end
end Bethe.Tree
