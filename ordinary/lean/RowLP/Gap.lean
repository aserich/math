module

public import RowLP.Scores

@[expose] public section

/-! Combine the evidence bound with the exact score contrast. -/

namespace RowLP
open Transfer
open Finset hiding diag
open MultiView MultiView.Many
noncomputable section
variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    (a : V) {z : Tuple V I → ℝ}
    {N r M : ℕ} {S : Tables V I} {A : Edge V → ℝ} {L δ κ : ℝ}

def evidence (N : ℕ) (S : Tables V I) (A : Edge V → ℝ) (U : Finset I) :=
  mass ends (charge N S A) U + ∑ i ∈ U, fluct N S A i

def Good (N : ℕ) (S : Tables V I) (A : Edge V → ℝ) (L : ℝ) (M : ℕ) : Prop :=
  ∀ U : Finset I, U.card ≤ M → evidence N S A U ≤ (U.card:ℝ)*L

theorem Good.budget (h : Good N S A L M) :
    Budget ends (charge N S A) (fun i => L - fluct N S A i) M := by
  intro U hU
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact le_sub_iff_add_le.mpr (h U hU)

theorem total_gain (hz : Rows z) (hs : Signal A L δ) (hn : 0 < N) :
    (∑ e, moved a z e * gain S A e) + wrong a z * (L+δ) ≤
      (demand a hz).F (charge N S A) := by
  rw [Demands.f_eq,wrong,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  change moved a z e * gain S A e + moved a z e * (L+δ) ≤
    moved a z e * (factor (objects e).card * ∑ p ∈ crossItems e, charge N S A p)
  by_cases he : moved a z e = 0
  · simp [he]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (upper_gain S a hs hn e (active a e he)) (hz.moved_nn a e)

theorem total_loss (hz : Rows z) (hs : Signal A L δ) (hL : 0 ≤ L+δ)
    (hn : 0 < N) (hc : ∀ i, fluct N S A i ≤ L) :
    (demand a hz).B (fun i => L-fluct N S A i) + (∑ i, usage a z i)*δ -
      wrong a z*(L+δ) - wrong a z*((1/N:ℝ)*L) ≤ ∑ i, loss a z i (due S A i) := by
  rw [← hz.total_missing a,Demands.B,sum_mul,sum_mul,sum_mul,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  change usage a z i * (L-fluct N S A i) + usage a z i * δ - missing z i*(L+δ)
    - missing z i*((1/N:ℝ)*L) ≤ _
  linarith only [lower_loss S a hz hs hL hn i (hc i)]

private theorem combine (G W H F B D Y δ κ L err : ℝ)
    (hg : G + W * H ≤ F)
    (hl : B + Y*δ - W*H - W*err ≤ D)
    (ht : F ≤ (1+κ)*B) (hu : B ≤ Y*L) (hk : 0 < κ) :
    G - D ≤ Y*(κ*L-δ) + W*err := by
  linarith only [hg,hl,ht,mul_le_mul_of_nonneg_left hu (show 0 ≤ κ by positivity)]

/-- Quantitative gap for all competitors simultaneously. The assumptions
involve only deterministic tables, row sums, cuts, and bounded object sets. -/
theorem assignment_gap (hz : Rows z)
    (hL : 0 ≤ L) (hd : 0 ≤ δ) (hs : Signal A L δ) (hk : 0 < κ) (hk' : 0 < r)
    (hr : (colors (Fintype.card V):ℝ)/r ≤ κ) (hn : 0 < N)
    (h : Good N S A L (size (Fintype.card V) r)) :
    value (weight S) z - value (weight S) (truth a) ≤
      (∑ i, usage a z i)*(κ*L-δ) + wrong a z * ((1/N:ℝ)*L) := by
  let K := Fintype.card V
  have hp : 1 ≤ K := Fintype.card_pos_iff.mpr ⟨a⟩
  let c := fun i => L - fluct N S A i
  have hc : ∀ i, fluct N S A i ≤ L := fun i =>
    sub_nonneg.mp (vertex_nonneg (charge_nn _ _ _) h.budget (hp.trans (size_ge K r)) i)
  have hg := total_gain (S := S) a hz hs hn
  have hl := total_loss a hz hs (add_nonneg hL hd) hn hc
  have ht := (demand a hz).bound (balanced a hz) hp hk'
    (charge_nn N S A) h.budget
  have hnB : 0 ≤ (demand a hz).B c :=
    sum_nonneg fun i _ => mul_nonneg ((demand a hz).y_nonneg i) (sub_nonneg.mpr (hc i))
  have ht' := ht.trans (mul_le_mul_of_nonneg_right (add_le_add_right hr 1) hnB)
  have hu : (demand a hz).B c ≤ (∑ i, usage a z i)*L := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_le_self _ (fluct_nn N S A i)) ((demand a hz).y_nonneg i)
  rw [hz.contrast a]
  exact combine _ _ _ _ _ _ _ _ _ _ _ hg hl ht' hu hk

def Robust (a : V) (S : Tables V I) (η : ℝ) : Prop :=
  ∀ w : Tuple V I → ℝ, (∀ e, |w e - weight S e| ≤ η) →
    ∀ z, Rows z → z ≠ truth a → value w z < value w (truth a)

theorem perturbation {η : ℝ} {w : Tuple V I → ℝ}
    (he : ∀ e, |w e - weight S e| ≤ η) (hz : Rows z) :
    value w z - value w (truth a) ≤
      value (weight S) z - value (weight S) (truth a) + wrong a z * (2*η) := by
  rw [hz.value_gap a,hz.value_gap a,wrong,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  unfold mistake
  split
  · next h => rw [sub_eq_zero.mpr (congrArg w h), sub_eq_zero.mpr (congrArg (weight S) h)]; simp
  · rw [mul_one,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hz.nonneg e)
    linarith only [(abs_le.mp (he e)).2,(abs_le.mp (he (diag (e a)))).1]

theorem recover {η : ℝ}
    (hL : 0 ≤ L) (hd : 0 ≤ δ) (hs : Signal A L δ) (hk : 0 < κ) (hk' : 0 < r)
    (hr : (colors (Fintype.card V):ℝ)/r ≤ κ) (hn : 0 < N)
    (h : Good N S A L (size (Fintype.card V) r))
    (hη : 0 ≤ η) (margin : κ*L + (1/N:ℝ)*L + 2*η < δ) :
    Robust a S η := by
  intro w hw z hz hne
  have ht := assignment_gap a hz hL hd hs hk hk' hr hn h
  have hm : wrong a z ≤ ∑ i, usage a z i := by
    rw [← hz.total_missing a]
    exact sum_le_sum fun i _ => hz.usage_lo a i
  have hs' : κ*L-δ ≤ 0 := by linarith only [margin,hη,show 0 ≤ (1/N:ℝ)*L by positivity]
  have hpos := hz.strict a hne
  linarith only [ht,perturbation a hw hz,mul_lt_mul_of_pos_left margin hpos,
    mul_le_mul_of_nonpos_right hm hs']

end
end RowLP
