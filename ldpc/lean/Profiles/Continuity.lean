module
public import Profiles.Population

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]
variable [DecidableEq T] [Nonempty Q]

namespace Population
variable {Z : Type} [TopologicalSpace Z] {s : Z → Population T Q b}
  {x : Z → T → Trial Q} (hs : Continuous s) (hx : Continuous x)

include hs hx
omit [Nonempty Q] in
theorem varying_feed (l : T) : Varies fun z => (s z).feed (x z) l := by
  refine Mix.channel_ct (μ := fun z => (s z).right.pick l)
    (G := fun z i => i.1.sent (x z) i.2)
    (fun z => (s z).right.law l ((s z).pos' l))
    (Stock.pick_ct (right_ct.comp hs) _ (fun z => (s z).pos' l))
    (fun z i => i.1.sent_ok _ _) ?_
  intro i A _ e f he hf
  exact i.1.sent_var i.2 (hx.comp he) hf

omit [Nonempty Q] in
theorem varying_whole (a : Owner T Q b) :
    Continuous fun z => (s z).whole (x z) a :=
  single_ct (G := fun z => (s z).taken (x z) a) a.ok.toChan _
    (fun i => varying_feed hs hx (a.tag i))

omit [Nonempty Q] in
theorem varying_open (a : Owner T Q b) (j : Fin a.degree) :
    Continuous fun z => (s z).openPort (x z) a j :=
  hole_ct (G := fun z => (s z).taken (x z) a) a.ok.toChan a.ok.ge _
    (fun z i => (s z).feed_ok _ (a.tag i)) (fun i => varying_feed hs hx (a.tag i)) j

theorem varying_update : Continuous fun z => (s z).update (x z) := by
  refine continuous_pi fun l => continuous_iff_continuousAt.mpr fun z => ?_
  exact ((s z).left.law l ((s z).pos l)).limit
    (μ := fun w => (s w).left.pick l) (y := fun w i => (s w).openPort (x w) i.1 i.2)
    (fun w => (s w).left.law l ((s w).pos l))
    (fun i => (Stock.pick_ct (left_ct.comp hs) l (fun w => (s w).pos l) i).continuousAt)
    (fun i => (varying_open hs hx i.1 i.2).continuousAt)

omit [Nonempty Q] in
theorem varying_score : Continuous fun z => (s z).score (x z) := by
  obtain ⟨c,hc⟩ := cap b
  refine Continuous.sub (Stock.eval_ct (f := fun z => (s z).whole (x z)) (c := c)
    (left_ct.comp hs) (varying_whole hs hx) ?_)
    (Stock.eval_ct (f := fun z (r : Check T Q b) => r.deduction (x z)) (c := c)
      (right_ct.comp hs) (fun r => continuous_const.mul (r.value_ct.comp hx))
      (fun z r => hc.subtract r _))
  exact fun z a => hc.root (D := (s z).taken (x z) a) a.ok.toChan
    (fun j => (s z).feed_ok _ (a.tag j)) _

omit hs hx

theorem bary (P : Population T Q b) (u : T → Trial Q) (l : T) :
    Bary (P.prior l) (P.update u l) := by
  intro i
  have he := ((P.left.law l (P.pos l)).formula
    (fun j => P.openPort u j.1 j.2) (Selection.Dist.continuous_apply i)).tsum_eq
  simp_rw [fun a j => P.open_bary u a j i] at he
  exact he.symm

theorem prior_ct (l : T) : Continuous fun P : Population T Q b => P.prior l := by
  let u := fun _ : T => pureLaw (Selection.Dist.uniform Q)
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hh (P : Population T Q b) : P.prior l i =
      av (P.update u l) (fun p => p i) := (P.bary u l i).symm
  change Continuous (fun P : Population T Q b => P.prior l i)
  simp_rw [hh]
  exact (av_ct (Selection.Dist.continuous_apply i)).comp ((continuous_apply l).comp
    (varying_update (s := id) (x := fun _ => u) continuous_id continuous_const))

theorem conditional_ct : Continuous fun P : Population T Q b => P.conditional := by
  obtain ⟨c,hc⟩ := cap b
  refine Continuous.add
    (Stock.eval_ct (f := fun (_ : Population T Q b) (a : Owner T Q b) => known a.prior a.obs.rate) (c := c) left_ct
      (fun _ => continuous_const) ?_)
    (Stock.eval_ct (f := fun (P : Population T Q b) (r : Check T Q b) => known (joint (P.prior ∘ r.tag)) r.obs.rate) (c := c)
      right_ct ?_ ?_)
  · exact fun _ a => (hc.known_bound a.ok.toChan _).trans
      (le_mul_of_one_le_right hc.1 a.toSlots.one_le)
  · intro r
    simp only [Inference.known_eq r.ok.toChan]
    exact Selection.Dist.continuous_E
      (joint_ct.comp (continuous_pi fun j => prior_ct (r.tag j))) fun _ => continuous_const
  · exact fun _ r => (hc.known_bound r.ok.toChan _).trans
      (le_mul_of_one_le_right hc.1 r.toSlots.one_le)

end Population

end
end Profiles

