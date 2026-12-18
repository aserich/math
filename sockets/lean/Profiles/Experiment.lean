module
public import Profiles.Overlap
public import Profiles.Stability

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {s : ℝ} [DecidableEq T]

/-- One observed design family, with arbitrary finite index sets. -/
structure Experiment (T Q : Type) [Fintype Q] (b : ℝ) where
  X : Type
  Y : Type
  S : Type
  [ix : Fintype X]
  [dx : DecidableEq X]
  [iy : Fintype Y]
  [isock : Fintype S]
  a : X → Owner T Q b
  r : Y → Check T Q b
  tag : S → T
  plan : Plan a r tag

attribute [instance] Experiment.ix Experiment.dx Experiment.iy Experiment.isock

namespace Experiment
variable (G H : Experiment T Q b)
def left (h : 0 < s) := Stock.of Owner.toSlots G.a h
def right (h : 0 < s) := Stock.of Check.toSlots G.r h
def cost (q : Quantity) := G.plan.average q

omit [DecidableEq T] in
theorem capacity (h : 0 < s) :
    (G.left h).slots = Fintype.card G.S / s := by
  rw [left,Stock.of_slots,Fintype.card_congr G.plan.vars.number]

theorem tag_count (h : 0 < s) (l : T) :
    (G.left h).quota l = count G.tag l / s := by
  rw [left,Stock.of_quota,← G.plan.vars.count_eq]

def small := ∀ l, count G.tag l ≤ count H.tag l

def error (h : 0 < s) := 4*b*(
  (G.left h).amount + (H.left h).amount - 2*((G.left h).common (H.left h)).amount +
  ((G.right h).amount + (H.right h).amount - 2*((G.right h).common (H.right h)).amount) +
  2*((H.left h).slots - ((G.left h).common (H.left h)).slots))

omit [DecidableEq T] in
theorem estimate (q : Quantity) (hb : 0 ≤ b) (h : 0 < s) (hsm : G.small H) :
    |G.cost q / s - H.cost q / s| ≤ G.error H h := by
  obtain ⟨I,fi,v,hv⟩ := identify G.a H.a
  obtain ⟨J,fj,w,hw⟩ := identify G.r H.r
  have he := G.plan.stability H.plan v w q hb hsm
  have hm := div_le_div_of_nonneg_right he h.le
  rw [← sub_div,abs_div,abs_of_pos h]
  refine hm.trans_eq ?_
  rw [error,H.capacity,left,left,right,right,overlap h v hv,overlap h w hw]
  simp only [Stock.of_amount,Stock.slots,Stock.of_eval,Function.comp_def]
  ring

end Experiment

end
end Profiles

