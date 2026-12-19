module

public import Capacity.Site

/-! No product approximation to the joint posterior is used.
One Shannon inequality for each subset of users. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (y : Messages ι)

theorem I_nonneg (S : Finset ι) : 0 ≤ P.I Q S := Ch.gain_nonneg _ _ _

theorem I_empty : P.I Q ∅ = 0 := by
  have he : Ch.full P.Visible ≤ Ch.see (P.other ∅) :=
    Ch.see_of (fun z j ↦ z ⟨j,by simp⟩) (fun _ ↦ rfl)
  have hlo := Ch.info_mono P.prior he
  rw [Ch.info_full] at hlo
  exact le_antisymm (sub_nonpos.mpr ((Ch.info_le P.prior _).trans hlo)) (P.I_nonneg Q ∅)

theorem slack_empty : P.slack Q ∅ = 0 := by rw [slack,sum_empty,sub_zero,I_empty]

theorem other_gain (S : Finset ι) :
    (Ch.see (P.other S)).gain P.prior (P.seen Q y) ≤
      ∑ i, if i ∈ S then 0 else (P.n i:ℝ) * P.v Q y i := by
  have h := Ch.gain_vector P.prior (P.seen Q y)
    (fun j : P.Other S ↦ fun u : P.Visible ↦ u j)
  refine h.trans (le_of_eq ?_)
  have hf (j : P.Other S) : (Ch.see (fun u : P.Visible ↦ u j)).gain P.prior
      (P.seen Q y) = P.field Q y j := by
    rw [Ch.gain_see,prior_coord];rfl
  simp_rw [hf,v_sum]
  exact P.sum_other S (P.field Q y)

/-- The slack may have either sign. -/
theorem subset (S : Finset ι) :
    P.G Q y + P.slack Q S ≤
      ∑ i, if i ∈ S then (P.n i:ℝ) - P.k i else (P.n i:ℝ)*P.v Q y i := by
  have h0 := P.other_gain Q y S
  have h1 := Ch.info_mono P.prior (Ch.pair_mono
    (Ch.left Q (Ch.all (Ch.input P.read (P.feedV y)))) (le_refl (Ch.see (P.other S))))
  have h2 : (P.prior.map (P.other S)).ent + P.I Q S =
      (Q.pair (Ch.see (P.other S))).info P.prior := by
    rw [I,Ch.gain,Ch.info_see,add_sub_cancel,Ch.info_swap]
  rw [prior_other_ent] at h2
  have hh : (P.seen Q y).residual P.prior + P.I Q S ≤
      P.prior.ent - (∑ i, if i ∈ S then 0 else (P.n i:ℝ)) +
        (∑ i, if i ∈ S then 0 else (P.n i:ℝ) * P.v Q y i) := by
    rw [Ch.gain] at h0
    rw [Ch.residual]
    change (Q.pair (Ch.see (P.other S))).info P.prior ≤
      ((P.seen Q y).pair (Ch.see (P.other S))).info P.prior at h1
    linarith only [h0,h1,h2]
  rw [slack,G,← add_sub_assoc]
  refine (sub_le_sub_right hh _).trans_eq ?_
  have hk : (∑ i ∈ S, (P.k i:ℝ)) = ∑ i, if i ∈ S then (P.k i:ℝ) else 0 := by
    rw [← sum_filter]; simp
  rw [prior_ent,hk,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  exact Fintype.sum_congr _ _ fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

theorem margin_subset {δ : ℝ} (h : P.Meets Q δ) (S : Finset ι) :
    P.G Q y + (if S = ∅ then 0 else δ) ≤
      ∑ i, if i ∈ S then (P.n i:ℝ) - P.k i else (P.n i:ℝ)*P.v Q y i := by
  refine le_trans (add_le_add_right ?_ _) (P.subset Q y S)
  split
  · subst S; exact (P.slack_empty Q).symm.le
  · exact h S ‹_›

end Layout
end
end Capacity

