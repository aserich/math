module
public import UE.Prices

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {V : Type} [Fintype V]

theorem price_compare (p a a' : V → ℝ) (b : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (h : ∑ i, p i * a i ≤ ∑ i, p i * a' i) :
    ∑ i, p i * (a i - b) ≤ ∑ i, max (a' i - b) 0 := by
  calc
    _ ≤ ∑ i, p i * (a' i - b) := by simp_rw [mul_sub, sum_sub_distrib]; linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hh := hp i
      rcases le_total b (a' i) with hx|hx
      · exact le_trans (mul_le_of_le_one_left (sub_nonneg.mpr hx) hh.2) (le_max_left _ _)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hh.1 (sub_nonpos.mpr hx)) (le_max_right _ _)

theorem allocationChoice {J : Type} [Fintype J] (p w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (i : J) (hmin : ∀ j, p i ≤ p j) :
    p i ≤ ∑ j, p j * w j := by
  calc
    p i = ∑ j, p i * w j := by rw [← Finset.mul_sum, hs, mul_one]
    _ ≤ _ := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hmin j) (hw j))

/-- The full finite price-regret bound in (3), with the positive denominator
    2 γ T cleared. The comparison assumption is the cost inequality for
    assigning to a cheapest slot in each clause. -/
theorem overload (T : ℕ) (p a : V → ℕ → ℝ) (b g : ℝ) (D L F : V → ℝ)
    (hb : 0 ≤ b) (hc : b ≤ 1) (hg : 0 ≤ g)
    (ha : ∀ i t, 0 ≤ a i t) (hd : ∀ i t, a i t ≤ D i)
    (hp : ∀ i, p i 0 = 0)
    (hs : ∀ i t, p i (t+1) = clipPrice (p i t+g*(a i t-b)))
    (hl : ∀ i, ∑ t ∈ range T, a i t = T * L i)
    (hm : ∀ t, ∑ i, p i t * a i t ≤ ∑ i, p i t * F i) :
    2*g*T*((∑ i, max (L i-b) 0) - ∑ i, max (F i-b) 0) ≤
      Fintype.card V + T*g^2 * ∑ i, (D i+1)^2 := by
  let u (i : V) : ℝ := if b ≤ L i then 1 else 0
  have hu (i : V) : 0 ≤ u i ∧ u i ≤ 1 := by unfold u; split <;> simp
  have hh : (∑ i, 2*g*(∑ t ∈ range T, (u i-p i t)*(a i t-b))) ≤
      ∑ i, (1+T*g^2*(D i+1)^2) :=
    sum_le_sum fun i _ => vertexBudget T (p i) (a i) (u i) b g (D i)
      (hu i).1 (hu i).2 hb hc (ha i) (hd i) (hp i) (hs i)
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hh
  have hp' (i : V) (t : ℕ) : 0 ≤ p i t ∧ p i t ≤ 1 := by
    cases t with
    | zero => simp [hp]
    | succ t => rw [hs]; exact clipped _
  have h1 : ∑ i, ∑ t ∈ range T, u i*(a i t-b) = T*∑ i, max (L i-b) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, sum_sub_distrib, hl, sum_const, card_range, nsmul_eq_mul]
    unfold u
    split
    · rename_i h; rw [max_eq_left (sub_nonneg.mpr h)]; ring
    · rename_i h; rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]; ring
  have h2 : ∑ i, ∑ t ∈ range T, p i t*(a i t-b) ≤ T*∑ i, max (F i-b) 0 := by
    rw [sum_comm]
    have he := sum_le_sum (s := range T) (fun t _ =>
      price_compare (fun i => p i t) (fun i => a i t) F b (fun i => hp' i t) (hm t))
    simpa [nsmul_eq_mul] using he
  apply le_trans _ hh
  simp_rw [show ∀ i t, (u i-p i t)*(a i t-b) = u i*(a i t-b)-p i t*(a i t-b)
      from fun i t => sub_mul _ _ _, sum_sub_distrib]
  rw [h1]
  linarith [mul_le_mul_of_nonneg_left h2 hg]

end
end UE

