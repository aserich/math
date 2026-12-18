module
public import Bethe.GWStem

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable {p q t s : ℝ} {N i j : ℕ} {u v : B.V}

theorem link_agree {e f : Bond W} {h g k : B.H}
    (hu : (B.cut N p).drop (B.attach h e g) (B.port h) ↔
      (B.cut N p).drop (B.attach h f k) (B.port h)) :
    B.Agree N p (B.port h) (B.attach h e g) (B.attach h f k) := by
  refine ⟨rfl,fun j hj => ?_,hu⟩
  simp [attach,splice,hj]

theorem closed {e f : Bond W} {h g k : B.H}
    (he : (B.cut N p).drop (B.attach h e g) (B.port h))
    (hf : (B.cut N p).drop (B.attach h f k) (B.port h)) (c : ℝ) :
    (B.cut N p).message c W (B.attach h e g) (B.port h) =
      (B.cut N p).message c W (B.attach h f k) (B.port h) := by
  have ha := B.link_agree (iff_of_true he hf)
  have hh : (B.area c N p).selector c (B.attach h e g) =
      (B.area c N p).selector c (B.attach h f k) := by
    refine selector_equal c fun P r => ?_
    erw [← Ink.plain_node,← Ink.plain_node]
    have hn : B.port h ∉ (B.area c N p).ports (B.attach h e g) :=
      fun hi => ((Omit.mem _ _ _).mp hi).2 he
    have hu : Ink.Back (B.dye c N p P) (B.dye c N p P) (r-1)
        (B.attach h e g) (B.attach h f k) (B.port h) (B.port h) :=
      ⟨by rw [ha.ports],fun hi => False.elim (hn hi)⟩
    exact (Ink.stem_iff hu).mp (ha.stem c P r)
  unfold Omit.message Omit.out Omit.win
  erw [ite_eq_left he,ite_eq_left hf,hh]

theorem uncut (ht : p ≤ t) (N : ℕ) (h g : B.H) (w : Mark W) :
    ¬ (B.cut N p).drop (B.attach h (w,t) g) (B.port h) :=
  fun hd => ht.not_gt ((B.cut_link ..).mp hd).2

theorem same_node (ht : p ≤ t) (hs : p ≤ s) (c : ℝ) (N : ℕ) (P : Paint)
    (w : Mark W) (h g : B.H) (r : ℕ) :
    (B.dye c N p P).node r (B.attach h (w,t) g) =
      (B.dye c N p P).node r (B.attach h (w,s) g) := by
  induction r generalizing h g with
  | zero =>
    exact (B.link_agree (iff_of_false (B.uncut ht N h g w) (B.uncut hs N h g w))).stem c P 0
  | succ r ih =>
    have ha := B.link_agree (iff_of_false (B.uncut ht N h g w) (B.uncut hs N h g w))
    have hu : Ink.Back (B.dye c N p P) (B.dye c N p P) (r+1-1)
        (B.attach h (w,t) g) (B.attach h (w,s) g) (B.port h) (B.port h) := by
      refine ⟨by rw [ha.ports],fun _ => ⟨?_,?_⟩⟩
      · change P.mark ((B.attach h (w,t) g).2 (B.port h)).1.1.val =
          P.mark ((B.attach h (w,s) g).2 (B.port h)).1.1.val
        rw [at_port,at_port]
      change (B.dye c N p P).node r (B.move (B.attach h (w,t) g) (B.port h)) =
        (B.dye c N p P).node r (B.move (B.attach h (w,s) g) (B.port h))
      rw [move_attach,move_attach]
      exact ih g h
    exact (Ink.stem_iff hu).mp (ha.stem c P _)

theorem same_message (ht : p ≤ t) (hs : p ≤ s) (c : ℝ) (N : ℕ)
    (w : Mark W) (h g : B.H) :
    (B.cut N p).message c W (B.attach h (w,t) g) (B.port h) =
      (B.cut N p).message c W (B.attach h (w,s) g) (B.port h) := by
  let X := (B.cut N p).win c W
  have he (h g : B.H) : X (B.attach h (w,t) g) = X (B.attach h (w,s) g) := by
    refine selector_equal (T:=B.area c N p) c fun P r => ?_
    erw [← Ink.plain_node,← Ink.plain_node]
    exact B.same_node ht hs c N P w h g r
  unfold Omit.message Omit.out
  erw [ite_eq_right (B.uncut ht N h g w),ite_eq_right (B.uncut hs N h g w)]
  change logOdds c (send c ((B.attach h (w,t) g).2 (B.port h)).1.1
      (X (B.attach h (w,t) g)) (X (B.move (B.attach h (w,t) g) (B.port h)))) =
    logOdds c (send c ((B.attach h (w,s) g).2 (B.port h)).1.1
      (X (B.attach h (w,s) g)) (X (B.move (B.attach h (w,s) g) (B.port h))))
  rw [move_attach,move_attach,at_port,at_port,he,he]

end
end Bethe.GW.Branch
