module

public import Capacity.FullSite

/-! Compare each full belief with the unpinned directed message before applying the union bound.
The inequality is conditional on a fixed matching, with expectation
over the sheet and the memoryless output. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net.Reveal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Net ι}
    (S : N.Reveal) (K : N.Keys) (Q : Ch N.P.Visible)

def tally (t : ℕ) (w : N.Sheet) (Y : N.Loc → Q.Y) :=
  let v := N.posterior BP.normalize (S.allow w) K (N.syndrome K w) (N.pin w) (N.weights Q Y) t
  ∑ l,∑ i,∑ q,∑ a,BP.loss (N.tapped w l i q a,v l i q a)

def risk (t : ℕ) (w : N.Sheet) := (N.channel Q w).E (S.tally K Q t w)

theorem per_edge (t : ℕ) (ht : 4*t ≤ N.depth) (l : N.Loc) (i : ι) (q : Bool) (a : N.P.Label i) :
    (N.space Q).E (fun x ↦ BP.loss (S.fullMark K Q t l i q a x)) ≤
    (N.space Q).E (fun x ↦ BP.loss (N.blank.mark K Q t l i q a x)) := by
  rw [S.posterior_law K Q t ht l i q a,
    (N.blank.exact_tree K Q t ht l i q a).eq BP.loss,Ch.marked_loss]
  exact Ch.mistake_anti ((S.refines K Q t l i q a).trans (S.restore K Q t l i q a))

theorem mean (t : ℕ) :
    (FD.unif N.Sheet).E (S.risk K Q t) =
      (N.space Q).E (fun x ↦ ∑ l,∑ i,∑ q,∑ a,BP.loss (S.fullMark K Q t l i q a x)) := by
  have he := N.product_law Q (fun _ ↦ S.tally K Q t)
  rw [FD.const] at he
  exact he.symm

def proxy (t : ℕ) (w : N.Sheet) (Y : N.Loc → Q.Y) :=
  let v := N.extrinsic N.bare K (N.syndrome K w) (N.pin w) (N.weights Q Y) t
  ∑ l,∑ i,∑ q,∑ a,BP.loss (N.tapped w l i q a,v l i q a)

def baseline (t : ℕ) (w : N.Sheet) := (N.channel Q w).E (proxy K Q t w)

theorem baseline_mean (t : ℕ) :
    (FD.unif N.Sheet).E (baseline K Q t) =
      (N.space Q).E (fun x ↦ ∑ l,∑ i,∑ q,∑ a,BP.loss (N.blank.mark K Q t l i q a x)) := by
  have he := N.product_law Q (fun _ ↦ proxy K Q t)
  rw [FD.const] at he
  simp only [mark,sent,blank_allow]
  exact he.symm

theorem no_worse (t : ℕ) (ht : 4*t ≤ N.depth) :
    (FD.unif N.Sheet).E (S.risk K Q t) ≤ (FD.unif N.Sheet).E (baseline K Q t) := by
  rw [S.mean,baseline_mean]
  simp only [FD.sum]
  exact Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun a _ ↦ S.per_edge K Q t ht l i q a

theorem full_bound (choice : N.Keys → N.Reveal) {δ : ℝ} {J T : ℕ}
    (hs : N.P.Steps δ N.F.w N.F.L J T) (hm : N.P.Meets Q δ)
    (s : ℕ) (ht : 4*(T+s) ≤ N.depth) :
    (FD.unif N.Keys).E (fun k ↦ (FD.unif N.Sheet).E ((choice k).risk k Q (T+s))) ≤
    Fintype.card N.Loc * (N.P.C * (tailZ s/2)) := by
  refine ((FD.unif N.Keys).mono (fun k ↦ (choice k).no_worse k Q _ ht)).trans ?_
  unfold baseline
  rw [← N.product_law Q (fun k ↦ proxy k Q (T+s))]
  exact N.total_bound Q hs hm s ht

end Net.Reveal
end
end Capacity


