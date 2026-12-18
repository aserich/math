module
public import Profiles.Experiment
public import Mathlib.Order.Filter.Curry

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {s : ℝ} [DecidableEq T]
variable {Z : Type} {L : Filter Z} {G H : Z → Experiment T Q b}
  {P : Population T Q b} {size : Z → ℝ} {hs : ∀ z, 0 < size z}

structure Approaches (G : Z → Experiment T Q b) (hs : ∀ z, 0 < size z)
    (L : Filter Z) (P : Population T Q b) : Prop where
  left : Tendsto (fun z => (G z).left (hs z)) L (𝓝 P.left)
  right : Tendsto (fun z => (G z).right (hs z)) L (𝓝 P.right)

namespace Approaches

theorem error (g : Approaches G hs L P) (h : Approaches H hs L P) :
    Tendsto (fun z => (G z).error (H z) (hs z)) L (𝓝 0) := by
  have ha := P.left.common_limit g.left h.left
  have hr := P.right.common_limit g.right h.right
  have hx := ((Stock.amount_ct.continuousAt.tendsto.comp g.left).add
    (Stock.amount_ct.continuousAt.tendsto.comp h.left)).sub
    ((Stock.amount_ct.continuousAt.tendsto.comp ha).const_mul 2)
  have hy := ((Stock.amount_ct.continuousAt.tendsto.comp g.right).add
    (Stock.amount_ct.continuousAt.tendsto.comp h.right)).sub
    ((Stock.amount_ct.continuousAt.tendsto.comp hr).const_mul 2)
  have hw := ((Stock.slots_ct.continuousAt.tendsto.comp h.left).sub
    (Stock.slots_ct.continuousAt.tendsto.comp ha)).const_mul 2
  simpa only [two_mul,sub_self,add_zero,mul_zero,Function.comp_def,Experiment.error] using
    (((hx.add hy).add hw).const_mul (4*b))

theorem transfer (g : Approaches G hs L P) (h : Approaches H hs L P)
    (he : ∀ᶠ z in L, (G z).small (H z)) {q : Quantity}
    (ht : Tendsto (fun z => (G z).cost q / size z) L (𝓝 c)) :
    Tendsto (fun z => (H z).cost q / size z) L (𝓝 c) := by
  have hx := g.error h
  have hn := zero_le_one.trans P.ge
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using ht.sub hx) (by simpa only [add_zero] using ht.add hx) ?_ ?_
  · filter_upwards [he] with z hz
    exact sub_le_comm.mp (abs_le.mp ((G z).estimate (H z) q hn (hs z) hz)).2
  · filter_upwards [he] with z hz
    have hu := (abs_le.mp ((G z).estimate (H z) q hn (hs z) hz)).1
    linarith

end Approaches

theorem two_limits {z : ℕ → Z → ℝ} {a : ℕ → ℝ}
    (h : ∀ n, Tendsto (z n) L (𝓝 (a n))) (g : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun w : ℕ × Z => z w.1 w.2) (atTop.curry L) (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    exact eventually_curry_iff.mpr ((g.eventually (lt_mem_nhds hl)).mono
      fun n hn => (h n).eventually (lt_mem_nhds hn))
  · intro l hl
    exact eventually_curry_iff.mpr ((g.eventually (gt_mem_nhds hl)).mono
      fun n hn => (h n).eventually (gt_mem_nhds hn))

theorem second {A : Type*} {f : Z → A} {d : Filter A} :
    Tendsto (fun z : ℕ × Z => f z.2) (atTop.curry L) d ↔ Tendsto f L d := by
  constructor
  · intro h s hs
    exact (eventually_curry_iff.mp (h.eventually hs)).exists.choose_spec
  · exact fun h => h.comp (tendsto_snd.mono_left curry_le_prod)

end
end Profiles

