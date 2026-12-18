module
public import UE.LowHall

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

/-- Layer-cake inequality with signed coefficients. The threshold may be
chosen after looking at the coefficients. -/
theorem layers {I : Type} [DecidableEq I] (w : I → ℝ) (s : Finset I)
    (u : I → ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hu : ∀ i ∈ s, u i ∈ Set.Icc (0:ℝ) r)
    (h : ∀ t : ℝ, 0 < t → (∑ i ∈ s, w i * mask (t ≤ u i)) ≤ a) :
    (∑ i ∈ s, w i * u i) ≤ a*r := by
  induction s using Finset.strongInductionOn generalizing r u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hn
    · simp [h0,mul_nonneg ha hr]
    obtain ⟨j,hj,hmin⟩ := s.exists_min_image u hn
    obtain ⟨hp,hq⟩ := hu j hj
    have hc : (∑ i ∈ s, w i)*u j ≤ a*u j := by
      rcases hp.eq_or_lt with he|he
      · simp [← he]
      apply mul_le_mul_of_nonneg_right _ he.le
      exact le_trans (le_of_eq (sum_congr rfl fun i hi => by
        rw [keep (hmin i hi),mul_one])) (h _ he)
    have hv (i) (hi : i ∈ s.erase j) : u i - u j ∈ Set.Icc (0:ℝ) (r-u j) :=
      ⟨sub_nonneg.mpr (hmin i (mem_of_mem_erase hi)),
        sub_le_sub (hu i (mem_of_mem_erase hi)).2 le_rfl⟩
    have ht (t : ℝ) (hh : 0 < t) :
        (∑ i ∈ s.erase j, w i * mask (t ≤ u i - u j)) ≤ a := by
      have hh' := h (t + u j) (add_pos_of_pos_of_nonneg hh hp)
      rw [← sum_erase_add _ _ hj,drop (not_le_of_gt (lt_add_of_pos_left _ hh)),
        mul_zero,add_zero] at hh'
      simpa only [le_sub_iff_add_le] using! hh'
    have h' := ih _ (erase_ssubset hj) (fun i => u i-u j) (sub_nonneg.mpr hq) hv ht
    have he := sum_erase_add s (fun i => w i*(u i-u j)) hj
    simp only [sub_self,mul_zero,add_zero] at he
    rw [he] at h'
    simp_rw [mul_sub,sum_sub_distrib,← Finset.sum_mul] at h'
    linarith only [h',hc]

def level (u : V → ℝ) (t : ℝ) := univ.filter (fun v => t ≤ u v)

omit [DecidableEq V] in
theorem level_mem {u : V → ℝ} {v} : v ∈ level u t ↔ t ≤ u v := by
  simp [level]

omit [DecidableEq V] in
theorem level_card (u : V → ℝ) (t : ℝ) :
    ((level u t).card:ℝ) = ∑ v, mask (t ≤ u v) := by
  simp [level,mask_def]

def balance (x : Table V m k) (b : ℝ) (S : Finset V) :=
  grant (debit V b) inside x S

omit [Fintype V] in
theorem balance_apply (x : Table V m k) (b : ℝ) (S) :
    balance x b S = -b*S.card + ∑ e, inside (x e) S := by
  rw [balance,grant_apply,debit]

end
end UE

