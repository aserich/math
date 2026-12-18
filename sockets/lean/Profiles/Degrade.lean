module
public import Profiles.Grid

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]
variable [DecidableEq T] [Fintype T]

namespace Population
variable (P : Population T Q b)
variable (n : ℕ) (u : T → Selection.Dist Q) (x : T → Trial Q) (l : T)

omit [Fintype T] in
theorem skip_sent (i : Fin (P.blankCheck l).degree) :
    (P.blankCheck l).sent x i = skipObs := by
  let r := P.blankCheck l
  have he (v : Fin r.degree → Selection.Dist Q) :
      testAt (skipObs (S := Config Q r.degree)) v i = skipObs := by
    have hu : slice (1 : Config Q r.degree → ℝ) v i = 1 := by
      funext a
      rw [slice,multi_eq]
      exact Selection.Dist.const _ _
    ext f
    exact congrArg f hu
  funext F
  change inputs (r.inlaws x) (fun v => testAt skipObs v i F) = skipObs F
  simp_rw [he]
  exact (inputs_mean _).const _

theorem skip_hole (i : Fin (P.blankOwner l (u l)).degree) :
    (P.grid n u).openPort x (P.blankOwner l (u l)) i = pureLaw (u l) := by
  let a := P.blankOwner l (u l)
  have he : omitAt ((P.grid n u).taken x a) i = vacant Q a.degree := by
    funext j
    have hr : j = i := Subsingleton.elim (α := Fin 1) _ _
    rw [hr,omitAt,Function.update_self]
    rfl
  change out (u l) (skipObs ⋆ₛ stack (omitAt ((P.grid n u).taken x a) i)) = _
  rw [he,stack_blank,skip_together,skip_out]

theorem discard : Finer ((P.grid n u).feed x l) (P.feed x l) := by
  let D := P.right
  let w := D.pick l
  let v := D.share n l
  let U := fun i : Pins (Check.toSlots (T := T) (Q := Q) (b := b)) => i.1.sent x i.2
  have hw := D.law l (P.pos' l)
  have hU (i) : Chan (U i) b := i.1.sent_ok x i.2
  refine thin_channel (a := D.sliceList n) (v := v) hw.prob hw.nn
    (fun i _ => D.share_le n _ (P.pos' l) i) hU
    (fun f hf => hw.channel_formula hU hf.ct) ?_
  intro f hf
  rw [feed_formula _ _ _ hf.ct,← D.loss_eq]
  exact D.padded_average n l (g := P.blankCheck) (fun _ => rfl)
    (fun i => U i f) (fun _ => skipObs f)
    (fun t i => congrFun (P.skip_sent x t i) f)

theorem weaker (a : Owner T Q b) (j) :
    Below ((P.grid n u).openPort x a j) (P.openPort x a j) := by
  have ht (P : Population T Q b) (i) : Chan (P.taken x a i) b := P.feed_ok x _
  have ho (P : Population T Q b) := stack_chan P.ge (omit_chan P.ge (ht P) j)
  exact compare_out (a.ok.both (ho (P.grid n u))) (a.ok.both (ho P))
    (compare_left (ho _) (ho _) a.ok.toChan
      (stack_order P.ge P.ge (omit_chan P.ge (ht _) j) (omit_chan P.ge (ht _) j)
        (omit_order (D := (P.grid n u).taken x a) (E := P.taken x a)
          (fun i => P.discard n u x (a.tag i)) j))) _

end Population

end
end Profiles

