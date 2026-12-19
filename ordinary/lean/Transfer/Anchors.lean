module

public import Transfer.Main

@[expose] public section

namespace Transfer
open Finset
noncomputable section
variable {I P E : Type*} [DecidableEq I] [DecidableEq P]
    {ends : P → Finset I} {K : ℕ}

structure Anchors (E : Type*) (ends : P → Finset I) (K : ℕ) where
  region : E → Finset I
  root : E → I
  items : E → Finset P
  mass : E → ℝ
  nonneg : ∀ e, 0 ≤ mass e
  mem : ∀ e, root e ∈ region e
  size : ∀ e, (region e).card ≤ K
  site : ∀ e p, p ∈ items e → ends p ⊆ region e

namespace Anchors
variable [Fintype E] [Fintype I] [Fintype P] (D : Anchors E ends K)

def X (p : P) := ∑ e, if p ∈ D.items e then D.mass e else 0
def Y (i : I) := ∑ e, if i ∈ (D.region e).erase (D.root e) then D.mass e else 0
def A (i : I) := ∑ e, if i = D.root e then D.mass e else 0

omit [DecidableEq P] [Fintype I] [Fintype P] in
 theorem y_nn (i : I) : 0 ≤ D.Y i := sum_nonneg fun e _ => by split <;> simp [D.nonneg]

omit [Fintype I] [DecidableEq I] in
theorem f_eq (w : P → ℝ) :
    (∑ p, D.X p*w p) = ∑ e, D.mass e * ∑ p ∈ D.items e, w p := by
  simp only [X,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]

omit [DecidableEq P] [Fintype P] in
theorem b_eq (c : I → ℝ) :
    (∑ i, D.Y i*c i) = ∑ e, D.mass e * ∑ i ∈ (D.region e).erase (D.root e), c i := by
  simp only [Y,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]

omit [DecidableEq P] [Fintype P] in
theorem a_eq (b : I → ℝ) :
    (∑ i, D.A i*b i) = ∑ e, D.mass e * b (D.root e) := by
  simp only [A,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem control {h : ℝ} (ratio : ∀ i, D.A i ≤ h*D.Y i) :
    Control ends K D.X D.Y h := by
  intro w c b hw hb hloc
  have hl : (∑ i, D.A i*b i) ≤ h * ∑ i, D.Y i*b i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio i) (hb i)
  refine le_trans ?_ hl
  rw [D.f_eq,D.b_eq,D.a_eq,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (D.nonneg e)
  have hi := hloc _ _ (D.mem e) (D.size e)
  have hinc : ∑ p ∈ D.items e, w p ≤ Transfer.mass ends w (D.region e) := by
    rw [Transfer.mass,← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_filter.mpr ⟨mem_univ _,D.site e p hp⟩) (fun p _ _ => hw p)
  linarith only [hi,hinc,sum_erase_add _ c (D.mem e)]

/-- Full statement for anchored demands. -/
theorem bound {h : ℝ} (hk : 1 ≤ K) (hh : 0 ≤ h)
    (ratio : ∀ i, D.A i ≤ h*D.Y i)
    (bal : ∀ p i, i ∈ ends p → D.X p ≤ D.Y i) {r : ℕ} (hr : 0 < r)
    {w : P → ℝ} {c : I → ℝ} (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c (K^(r+1))) :
    (∑ p, D.X p*w p) ≤ (1+h*(colors K:ℝ)/r) * ∑ i, D.Y i*c i :=
  transfer_bound hk hh D.y_nn bal (D.control ratio) hr hw hb

end Anchors
end
end Transfer

