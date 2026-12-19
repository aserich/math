module

public import MultiView.ManyFees

@[expose] public section

/-! The LP optimum is unique over all real feasible plans. -/

namespace MultiView.Many
open Finset
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def value (w z : Tuple V I → ℝ) : ℝ := ∑ e, z e * w e

variable (a : V) (W : Tables V I) (c : I → ℝ)
    {z : Tuple V I → ℝ} {δ L : ℝ}

theorem one_step (hd : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i)
    (hl : ∀ i, Loss (known W i) (c i) δ) (hz : Feasible z)
    (t : ℕ) (hu : ∀ e, H a W c t e ≤ c (e a)) :
    value (weight W) z + value (H a W c t) z - value (H a W c (t+1)) z +
      wrong a z * δ ≤ value (weight W) (truth a) := by
  let u := H a W c t
  let F := price a c u W δ
  have hs (i : I) : ∑ e, z e * F i (group e i) ≤ weight W (diag i) := by
    obtain ⟨π,hπ⟩ := hz.mixtures (diag i)
    exact hπ.bound _ (price_empty a c u W δ i) _
      (sum_price a c u W hd i (hc i) hu (H_diag a W c t i) (hl i))
  unfold value wrong
  rw [eval_truth, sum_mul, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hs i)
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [← mul_sum, mul_assoc (z e), ← mul_add, ← mul_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pointwise a c W δ t e) (hz.nonneg e)

theorem potential (hz : Feasible z) (t : ℕ) (hu : ∀ e, H a W c t e ≤ c (e a))
    (hl : ∀ i, c i ≤ L) :
    value (H a W c t) z ≤ wrong a z * L := by
  unfold value wrong
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hz.nonneg e)
  unfold mistake
  split
  · next he =>
    conv_lhs => rw [he]
    rw [H_diag, zero_mul]
  · rw [one_mul]
    exact (hu e).trans (hl _)

theorem assignment_gap {r M : ℕ} (hd : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i)
    (upper : ∀ i, c i ≤ L)
    (hw : ∀ p, 0 ≤ falseWeight W p)
    (hb : LocalBudget ends (falseWeight W) c M)
    (hM : (Fintype.card V+1)^r ≤ M)
    (hl : ∀ i, Loss (known W i) (c i) δ) (hz : Feasible z) :
    (r:ℝ) * (value (weight W) z - value (weight W) (truth a) + wrong a z * δ) ≤
      wrong a z * L := by
  have bound (t : ℕ) (ht : t ≤ r) (e : Tuple V I) : H a W c t e ≤ c (e a) :=
    (arena a I).value_le _ c hw hb t ((Nat.pow_le_pow_right (by omega) ht).trans hM) e
  have step (t : ℕ) (ht : t ≤ r) :
      (t:ℝ)*(value (weight W) z - value (weight W) (truth a) + wrong a z * δ) ≤
        value (H a W c t) z := by
    induction t with
    | zero => simp [value, H, Arena.value]
    | succ t ih =>
      have htr := Nat.le_of_succ_le ht
      have hs := one_step a W c hd hc hl hz t (bound _ htr)
      rw [Nat.cast_succ]
      linarith only [hs, ih htr]
  exact (step r le_rfl).trans (potential a W c hz r (bound _ le_rfl) upper)


theorem value_gap (w : Tuple V I → ℝ) (hz : Feasible z) :
    value w z - value w (truth a) = ∑ e, z e * (w e - w (diag (e a))) := by
  have he : ∑ e, z e * w (diag (e a)) = ∑ i, w (diag i) := by
    calc
      _ = ∑ e, ∑ i, (if e a = i then z e else 0) * w (diag i) := by simp [ite_mul]
      _ = ∑ i, (∑ e, if e a = i then z e else 0) * w (diag i) := by
        rw [sum_comm]
        simp_rw [sum_mul]
      _ = _ := by simp [hz.rows]
  simp only [value, mul_sub, sum_sub_distrib, he, eval_truth]

theorem perturbation {η : ℝ} {w : Tuple V I → ℝ}
    (he : ∀ e, |w e - weight W e| ≤ η) (hz : Feasible z) :
    value w z - value w (truth a) ≤
    value (weight W) z - value (weight W) (truth a) + wrong a z * (2*η) := by
  rw [value_gap _ _ hz, value_gap _ _ hz, wrong, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  unfold mistake
  split
  · next h => rw [sub_eq_zero.mpr (congrArg w h), sub_eq_zero.mpr (congrArg (weight W) h)]; simp
  · rw [mul_one, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hz.nonneg e)
    linarith only [(abs_le.mp (he e)).2, (abs_le.mp (he (diag (e a)))).1]

def Stable (a : V) (W : Tables V I) (η : ℝ) : Prop :=
  ∀ w : Tuple V I → ℝ, (∀ e, |w e - weight W e| ≤ η) →
    ∀ z, Feasible z → z ≠ truth a → value w z < value w (truth a)

theorem stable {r M : ℕ} {η : ℝ} (hd : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i)
    (upper : ∀ i, c i ≤ L) (hw : ∀ p, 0 ≤ falseWeight W p)
    (hb : LocalBudget ends (falseWeight W) c M)
    (hM : (Fintype.card V+1)^r ≤ M)
    (hl : ∀ i, Loss (known W i) (c i) δ)
    (ht : L < (r:ℝ)*(δ-2*η)) : Stable a W η := by
  intro w he z hz hne
  have hg := assignment_gap a W c hd hc upper hw hb hM hl hz
  have hh := mul_lt_mul_of_pos_left ht (hz.strict a hne)
  by_contra! hfail
  have hv := (sub_nonneg.mpr hfail).trans (perturbation a _ he hz)
  linarith only [hg, hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hv]

end
end MultiView.Many
