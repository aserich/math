module
public import Profiles.Budget

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]
variable [DecidableEq T]

abbrev LeftStock (T Q : Type) [Fintype Q] (b : ℝ) :=
  Stock (Owner.toSlots (T := T) (Q := Q) (b := b))
abbrev RightStock (T Q : Type) (b : ℝ) :=
  Stock (Check.toSlots (T := T) (Q := Q) (b := b))

/-- The weights may be irrational and have infinite support. Total
    owner weight need not be one when using an external normalization. -/
structure Population (T Q : Type) [DecidableEq T] [Fintype Q] (b : ℝ) where
  ge : 1 ≤ b
  left : LeftStock T Q b
  right : RightStock T Q b
  pos : ∀ l, 0 < left.quota l
  balance : ∀ l, left.quota l = right.quota l

namespace Population
variable (P : Population T Q b)

def coords := (P.left,P.right)
instance : TopologicalSpace (Population T Q b) := TopologicalSpace.induced coords inferInstance
theorem coords_ct : Continuous (coords (T := T) (Q := Q) (b := b)) := continuous_induced_dom
theorem left_ct : Continuous (left (T := T) (Q := Q) (b := b)) := coords_ct.fst
theorem right_ct : Continuous (right (T := T) (Q := Q) (b := b)) := coords_ct.snd

theorem conv {Z : Type} {L : Filter Z} {s : Z → Population T Q b}
    (h : Tendsto (fun z => (s z).left) L (𝓝 P.left))
    (g : Tendsto (fun z => (s z).right) L (𝓝 P.right)) :
    Tendsto s L (𝓝 P) := by
  rw [show 𝓝 P = comap coords (𝓝 P.coords) from nhds_induced _ _,tendsto_comap_iff]
  exact h.prodMk_nhds g

theorem pos' (l : T) : 0 < P.right.quota l := P.balance l ▸ P.pos l

def feed (x : T → Trial Q) (l : T) :=
  channel b (P.right.pick l) fun i => i.1.sent x i.2

theorem feed_ok (x : T → Trial Q) (l : T) : Chan (P.feed x l) b :=
  (P.right.law l (P.pos' l)).channel_ok P.ge fun i => i.1.sent_ok x i.2

theorem feed_formula (x : T → Trial Q) (l : T) {F : (Q → ℝ) → ℝ} (hF : Continuous F) :
    P.feed x l F =
      P.right.eval (fun r => ∑ j, if r.tag j = l then r.sent x j F else 0) / P.right.quota l := by
  obtain ⟨c,hc⟩ := bound_chan hF b
  exact ((P.right.law l (P.pos' l)).channel_formula
    (C := fun z => z.1.sent x z.2) (fun i => i.1.sent_ok x i.2) hF).unique
      (P.right.pick_sum l (P.pos' l) (f := fun z => z.1.sent x z.2 F) (c := c)
        fun i => hc (i.1.sent_ok _ _))

def taken (x : T → Trial Q) (a : Owner T Q b) := P.feed x ∘ a.tag
def whole (x : T → Trial Q) (a : Owner T Q b) := single a.prior a.obs.rate (P.taken x a)
def openPort (x : T → Trial Q) (a : Owner T Q b) := hole a.prior a.obs.rate (P.taken x a)
variable [Nonempty Q]
def update (x : T → Trial Q) (l : T) :=
  blend (P.left.pick l) (fun i => P.openPort x i.1 i.2)

omit [Nonempty Q] in
theorem open_bary (x : T → Trial Q) (a : Owner T Q b) (i) :
    Bary a.prior (P.openPort x a i) :=
  (a.ok.both (stack_chan P.ge (omit_chan P.ge (D := P.taken x a)
    (fun j => P.feed_ok x (a.tag j)) i))).bary _

theorem update_formula (x : T → Trial Q) (l : T) {F : Selection.Dist Q → ℝ} (hF : Continuous F) :
    av (P.update x l) F = P.left.eval (fun a =>
      ∑ j, if a.tag j = l then av (P.openPort x a j) F else 0) / P.left.quota l := by
  obtain ⟨c,hc⟩ := av_bound hF
  exact ((P.left.law l (P.pos l)).formula (fun i => P.openPort x i.1 i.2) hF).unique
    (P.left.pick_sum l (P.pos l) (f := fun i => av (P.openPort x i.1 i.2) F)
      (c := c) fun _ => hc _)

def score (x : T → Trial Q) :=
  P.left.eval (P.whole x) - P.right.eval (fun r => r.deduction x)

def prior (l : T) : Selection.Dist Q :=
  let w := P.left.pick l
  let f := fun i => ∑' z, w z * z.1.prior i
  have hm := P.left.law l (P.pos l)
  have he (i) : av (blend w (fun z => pureLaw z.1.prior))
      (fun p => p i) = f i := by
    have hh := (hm.formula (fun z => pureLaw z.1.prior) (Selection.Dist.continuous_apply i)).tsum_eq
    simp only [av_pure] at hh
    exact hh.symm
  ⟨f,fun _ => tsum_nonneg fun z => mul_nonneg (hm.nn z) (z.1.prior.nn _),by
    simp_rw [← he]
    rw [← (av_reg _).sum univ (f := fun i (p : Selection.Dist Q) => p i)
      (fun i _ => Selection.Dist.continuous_apply i)]
    simp [av_const]⟩

def conditional :=
  P.left.eval (fun a => known a.prior a.obs.rate) +
    P.right.eval (fun r => known (joint (P.prior ∘ r.tag)) r.obs.rate)

end Population

end
end Profiles

