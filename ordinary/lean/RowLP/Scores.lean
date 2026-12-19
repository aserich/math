module

public import RowLP.Grid

@[expose] public section

/-! Bounds on the scores used and lost by a fractional assignment. -/

namespace RowLP
open Transfer
open Finset hiding diag
open MultiView.Many
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    (N : ℕ) (S : Tables V I) (A : Edge V → ℝ)

def fluct (i : I) := ∑ p : Edge V, dropCost (Fintype.card V) N (A p) (S (p,i,i))

def charge (u : Item V I) :=
  if u.2.1 = u.2.2 then 0 else score (Fintype.card V*N) (A u.1) (S u)

omit [Fintype I] [DecidableEq I] in
theorem fluct_nn (i : I) : 0 ≤ fluct N S A i := sum_nonneg fun _ _ => drop_nn _ _ _ _

omit [Fintype I] in
theorem charge_nn (p : Item V I) : 0 ≤ charge N S A p := by
  unfold charge
  split
  · exact le_rfl
  · exact score_nonneg _ _ _

variable {A N} {L δ : ℝ} (a : V) {z : Tuple V I → ℝ}

omit [Fintype I] in
theorem upper_gain (hs : Signal A L δ) (hn : 0 < N)
    (e : Tuple V I) (he : e ≠ diag (e a)) :
    gain S A e + (L+δ) ≤ factor (objects e).card * (∑ u ∈ crossItems e, charge N S A u) := by
  let k := (objects e).card
  have hk : 2 ≤ k := several a e he
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hA : L+δ ≤ 1/(2*(k:ℝ)) * crossing e A := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (crossing_ge hs he)
      (show 0 ≤ 1/(2*(k:ℝ)) by positivity))
    change _ = 1/(2*(k:ℝ)) * (2*(k:ℝ)*(L+δ))
    field_simp
  apply le_trans (add_le_add le_rfl hA)
  rw [gain,cross_sum,crossing,crossing,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases h : e p.val.1 = e p.val.2
  · simp [h]
  · simpa only [k,charge,entry,ne_eq,h,not_false_eq_true,ite_true,ite_false] using
      line_upper hk (width e) hn (A p) (S (entry e p))

theorem lower_loss (hz : Rows z) (hs : Signal A L δ) (hL : 0 ≤ L+δ) (hn : 0 < N)
    (i : I) (hc : fluct N S A i ≤ L) :
    (usage a z i - missing z i)*(L+δ) - usage a z i * fluct N S A i -
        missing z i * ((1/N:ℝ)*L) ≤ loss a z i (due S A i) := by
  obtain ⟨q,hq,hy,hy',hj⟩ := grid_point (Fintype.card_pos_iff.mpr ⟨a⟩) hn
    (hz.missing_nn a i) (hz.usage_lo a i) (hz.usage_hi a i)
  have hq' : 0 < q := by linarith
  let b := (q-1)/(2*q)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have pair : b * loss a z i A - q * (missing z i * fluct N S A i)
      ≤ loss a z i (due S A i) := by
    unfold loss fluct
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro p _
    have hl := hz.lost_bounds a i p
    have hp := mul_le_mul_of_nonneg_left (line_lower hq hj (A p) (S (p,i,i))) hl.1
    have hd := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl.2 (drop_nn (Fintype.card V) N (A p) (S (p,i,i)))) hq'.le
    unfold due b
    linarith only [hp,hd]
  have en : (usage a z i - missing z i)*(L+δ) ≤ b * loss a z i A := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hz.loss_ge a hs i) hb)
    have hv : usage a z i - missing z i ≤ b * (2 * usage a z i) := by
      unfold b
      field_simp
      linarith only [hy]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv hL
  have he := mul_le_mul_of_nonneg_right hy' (fluct_nn N S A i)
  have he' := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (hz.missing_nn a i) (show (0:ℝ) ≤ 1/N by positivity))
  linarith only [pair,en,he,he']

end
end RowLP
