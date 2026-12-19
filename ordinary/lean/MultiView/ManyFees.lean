module

public import MultiView.ManyTree

@[expose] public section

/-!
For each nonempty group of views, take the maximum possible charge to its
object. Two disjoint groups, one containing the anchor, together cost at
most one budget. This suffices for all the local partitions in the LP.
-/

namespace MultiView.Many
open Finset
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

variable (a : V) (c : I → ℝ) (u : Tuple V I → ℝ)

def charge (i : I) (e : Tuple V I) :=
  if e a = i then u e else c i - (arena a I).offer u e i

def fee (i : I) (B : Finset V) :=
  if B = ∅ then 0 else best (charge a c u i) (fun e => group e i = B)

def allowance (δ : ℝ) (B : Finset V) :=
  if a ∈ B ∧ B ≠ univ then δ else 0

def price (W : Tables V I) (δ : ℝ) (i : I) (B : Finset V) :=
  inside (known W i) B + fee a c u i B + allowance a δ B

omit [Fintype I] [DecidableEq I] in
theorem inside_empty (w : Edge V → ℝ) : inside w ∅ = 0 := by simp [inside]

theorem price_empty (W : Tables V I) (δ : ℝ) (i : I) : price a c u W δ i ∅ = 0 := by
  simp [price, inside_empty, fee, allowance]

theorem charge_le (e : Tuple V I) (i : I) (h : (group e i).Nonempty) :
    charge a c u i e ≤ fee a c u i (group e i) := by
  rw [fee, ite_eq_right h.ne_empty]
  exact le_best _ rfl

theorem fee_le (i : I) (B : Finset V) (hc : 0 ≤ c i)
    (hu : ∀ e, u e ≤ c (e a)) : fee a c u i B ≤ c i := by
  unfold fee
  split
  · exact hc
  · rcases best_cases (charge a c u i) (fun e => group e i = B) with he|⟨e,_,he⟩
    · exact he.le.trans hc
    · rw [← he, charge]
      split
      · next ha => exact (hu e).trans (congrArg c ha).le
      · exact sub_le_self _ (best_nonneg _ _)

theorem fee_all (i : I) (he : u (diag i) = 0) : fee a c u i univ = 0 := by
  unfold fee
  split
  · rfl
  · rcases best_cases (charge a c u i) (fun e => group e i = univ) with hz|⟨e,h,hz⟩
    · exact hz
    · rw [← hz, group_all.mp h, charge, ite_eq_left (show diag i a = i from rfl), he]

theorem pair_fee (i : I) {A B : Finset V} (ha : a ∈ A) (hd : Disjoint A B)
    (hc : 0 ≤ c i) (hu : ∀ e, u e ≤ c (e a)) :
    fee a c u i A + fee a c u i B ≤ c i := by
  have hl := fee_le a c u i A hc hu
  by_cases hb : B = ∅
  · simp [hb, fee] at hl ⊢
    exact hl
  conv_lhs => rhs; rw [fee, ite_eq_right hb]
  rcases best_cases (charge a c u i) (fun e => group e i = B) with hz|⟨e,he,hz⟩
  · rw [hz,add_zero]
    exact hl
  have hn : e a ≠ i := fun h => disjoint_left.mp hd ha (he ▸ (mem_group _ _ _).mpr h)
  rw [← hz, charge, ite_eq_right hn]
  have ho : fee a c u i A ≤ (arena a I).offer u e i := by
    rw [fee, ite_eq_right (show A.Nonempty from ⟨a,ha⟩).ne_empty]
    rcases best_cases (charge a c u i) (fun f => group f i = A) with hf|⟨f,hf,hv⟩
    · rw [hf]
      exact best_nonneg _ _
    · have hg : f a = i := (mem_group _ _ _).mp (hf.symm ▸ ha)
      rw [← hv, charge, ite_eq_left hg]
      apply le_best
      exact compatible a hg (by rw [he,hf]; exact hd.symm)
  linarith


theorem sum_fees (i : I) (hc : 0 ≤ c i) (hu : ∀ e, u e ≤ c (e a))
    {P : Part V} (hp : Split P) (hn : univ ∉ P) :
    ∑ B ∈ P, fee a c u i B ≤ ((P.card:ℝ)-1)*c i := by
  obtain ⟨A,hA,ha⟩ := hp.covers a
  have nt : 2 ≤ (P.card:ℝ) := by exact_mod_cast hp.at_least_two a hn
  have hsum : ∑ B ∈ P.erase A, fee a c u i B ≤ ∑ _B ∈ P.erase A, (c i - fee a c u i A) := by
    apply sum_le_sum
    intro B hB
    obtain ⟨hne,hb⟩ := mem_erase.mp hB
    linarith only [pair_fee a c u i ha (hp.disjoint hA hb hne.symm) hc hu]
  rw [sum_const, card_erase_of_mem hA, nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨_,hA⟩),
    Nat.cast_one] at hsum
  have hnn : 0 ≤ fee a c u i A := by unfold fee; split; exact le_rfl; exact best_nonneg _ _
  rw [← add_sum_erase _ _ hA]
  linarith only [hsum, mul_nonneg (show 0 ≤ (P.card:ℝ)-2 by linarith) hnn]

theorem sum_price (W : Tables V I) {δ : ℝ} (hd : 0 ≤ δ)
    (i : I) (hc : 0 ≤ c i) (hu : ∀ e, u e ≤ c (e a)) (he : u (diag i) = 0)
    (hl : Loss (known W i) (c i) δ) (P : Part V) (hp : Split P) :
    ∑ B ∈ P, price a c u W δ i B ≤ weight W (diag i) := by
  by_cases hn : univ ∈ P
  · rw [hp.trivial hn, sum_singleton, price, fee_all _ _ _ _ he, weight_diag]
    simp [inside, allowance]
  have ht : ∑ B ∈ P, allowance a δ B = δ := by
    obtain ⟨A,hA,ha⟩ := hp.covers a
    rw [sum_eq_single_of_mem A hA]
    · exact ite_eq_left ⟨ha, fun he' => hn (he' ▸ hA)⟩
    · intro B hb hne
      exact ite_eq_right (fun h => hne (hp.unique _ hb _ hA a h.1 ha))
  have ht' : 2 ≤ (P.card:ℝ) := by exact_mod_cast hp.at_least_two a hn
  unfold price
  rw [sum_add_distrib, sum_add_distrib, ht, weight_diag]
  linarith only [sum_fees a c u i hc hu hp hn, hl P hp hn,
    mul_nonneg (show 0 ≤ (P.card:ℝ)-2 by linarith) hd]


theorem fees_pay (e : Tuple V I) :
    u e - ∑ i ∈ (arena a I).others e, ((arena a I).offer u e i - c i) ≤
    ∑ i, fee a c u i (group e i) := by
  have ha : e a ∈ univ.image e := mem_image_of_mem _ (mem_univ _)
  have hi : u e ≤ fee a c u (e a) (group e (e a)) := by
    simpa [charge] using charge_le a c u e (e a) ⟨a, by simp⟩
  have ho : ∑ i ∈ others a e, (c i - (arena a I).offer u e i) ≤
      ∑ i ∈ others a e, fee a c u i (group e i) := by
    apply sum_le_sum
    intro i he
    obtain ⟨hn, he'⟩ := mem_erase.mp he
    obtain ⟨v,_,hv⟩ := mem_image.mp he'
    simpa [charge, Ne.symm hn] using charge_le a c u e i ⟨v, by simp [hv]⟩
  have heq : ∑ i, fee a c u i (group e i) = ∑ i ∈ univ.image e, fee a c u i (group e i) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hn
    have hz : group e i = ∅ := by
      ext v
      simp only [mem_group,notMem_empty,iff_false]
      exact fun eq => hn (mem_image.mpr ⟨v,mem_univ _,eq⟩)
    simp [hz,fee]
  rw [heq, ← add_sum_erase _ _ ha, sub_eq_add_neg, ← sum_neg_distrib]
  simp_rw [neg_sub]
  exact add_le_add hi ho

theorem allowances (δ : ℝ) (e : Tuple V I) :
    ∑ i, allowance a δ (group e i) = mistake a e * δ := by
  rw [sum_eq_single_of_mem (e a) (mem_univ _)]
  · simp [allowance, group_all, mistake, ite_mul]
  · intro i _ hi
    simp [allowance, Ne.symm hi]

theorem pointwise (W : Tables V I) (δ : ℝ) (t : ℕ) (e : Tuple V I) :
    weight W e + H a W c t e - H a W c (t+1) e + mistake a e * δ ≤
      ∑ i, price a c (H a W c t) W δ i (group e i) := by
  have hs : H a W c (t+1) e = (∑ p ∈ (arena a I).items e, falseWeight W p) +
      ∑ i ∈ (arena a I).others e, ((arena a I).offer (H a W c t) e i - c i) := rfl
  unfold price
  rw [decomposition a, hs, sum_add_distrib, sum_add_distrib, allowances]
  linarith only [fees_pay a c (H a W c t) e]

end
end MultiView.Many
