module
public import Robustness.Charge

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Each endpoint pays at most half unless its winning region is the edge
itself. In the latter case the other endpoint's whole budget fits. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}
    (s : ∀ i, Charge ends w c K i)

def remaining (i : I) := c i - (s i).rate
def residual [Fintype I] (p : P) := w p - ∑ i, (s i).paid p

theorem residual_le [Fintype I] (p : P) : residual s p ≤ w p :=
  sub_le_self _ (sum_nonneg fun i _ => (s i).paid_nn p)

theorem weight_one (pair : Pairs ends w) (simpw : Simple ends w)
    (hw : ∀ p, 0 ≤ w p) (p : P) (hp : 0 < w p) : mass ends w (ends p) = w p := by
  unfold mass
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · simp
  intro q _ hq
  split
  · next h =>
    exact le_antisymm (not_lt.mp fun ht => hq (simpw q p ht hp (pair.same ht hp h))) (hw _)
  · rfl

theorem pair_payment (pair : Pairs ends w) (simpw : Simple ends w) (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c M) (hM : K ≤ M)
    {p : P} {i j : I} (ne : i ≠ j) (e : ends p = {i,j})
    (hp : 0 < (s i).plan.pay p) (small : (s i).plan.set.card ≤ 2) :
    (s i).paid p + (s j).paid p ≤ w p := by
  have he : ends p = (s i).plan.set := eq_of_subset_of_card_le
    ((s i).plan.site p hp).2 (by rw [pair p (hp.trans_le ((s i).plan.bounded p))];exact small)
  have he' := (s i).full_eq
  rw [gap,← he,weight_one pair simpw hw p (hp.trans_le ((s i).plan.bounded p)),
    e,sum_pair ne] at he'
  have cost (k) : (s k).paid p ≤ (s k).full :=
    ((s k).paid_le p).trans (single_le_sum (f:=(s k).plan.pay)
      (fun x _ => (s k).plan.nn x) (mem_univ p))
  linarith only [he',cost i,cost j,(s j).full_le hb hM]

theorem half_payment (hw : ∀ p, 0 ≤ w p)
    {p : P} {i : I} (h : ¬ (0 < (s i).plan.pay p ∧ (s i).plan.set.card ≤ 2)) :
    2*(s i).paid p ≤ w p := by
  by_cases hp : 0 < (s i).plan.pay p
  · have hs : 3 ≤ (s i).plan.set.card := Nat.lt_of_not_ge (fun hle => h ⟨hp,hle⟩)
    have hh : 2 ≤ den (s i).plan.set :=
      le_trans (by linarith only [show (3:ℝ) ≤ (s i).plan.set.card by exact_mod_cast hs] :
        2 ≤ ((s i).plan.set.card:ℝ)-1) (le_max_left _ _)
    have he := div_mul_cancel₀ ((s i).plan.pay p) (den_pos (s i).plan.set).ne'
    change (s i).paid p * den (s i).plan.set = (s i).plan.pay p at he
    linarith only [mul_le_mul_of_nonneg_left hh ((s i).paid_nn p),he,(s i).plan.bounded p]
  · linarith only [(s i).paid_le p,not_lt.mp hp,hw p]

theorem residual_nn [Fintype I] (pair : Pairs ends w) (simpw : Simple ends w)
    (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c M) (hM : K ≤ M) (p : P) :
    0 ≤ residual s p := by
  apply sub_nonneg.mpr
  by_cases hp : 0 < w p
  case neg =>
    exact le_trans (sum_nonpos fun j _ => (s j).paid_le p |>.trans (((s j).plan.bounded p).trans (not_lt.mp hp))) (hw p)
  rw [← sum_subset (subset_univ (ends p)) ?_]
  · obtain ⟨i,j,ne,e⟩ := card_eq_two.mp (pair p hp)
    rw [e,sum_pair ne]
    by_cases h : 0 < (s i).plan.pay p ∧ (s i).plan.set.card ≤ 2
    · exact pair_payment s pair simpw hw hb hM ne e h.1 h.2
    by_cases k : 0 < (s j).plan.pay p ∧ (s j).plan.set.card ≤ 2
    · rw [add_comm]
      rw [pair_comm] at e
      exact pair_payment s pair simpw hw hb hM ne.symm e k.1 k.2
    linarith only [half_payment s hw h,half_payment s hw k]
  · intro j _ hj
    exact le_antisymm (not_lt.mp fun h => hj ((s j).plan.site p
      (h.trans_le ((s j).paid_le p))).1) ((s j).paid_nn p)

end
end Transfer.Short
