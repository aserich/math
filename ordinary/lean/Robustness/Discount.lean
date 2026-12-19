module
public import Robustness.Conservation

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Each normalized charge occurs with multiplier one in the total deficit. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}
variable [DecidableEq P] {E : Type*} (D : Demands E ends K)

omit [DecidableEq P] in
theorem individual (s : ∀ i, Charge ends w c K i)
    (hw : ∀ p, 0 ≤ w p) (e : E) (he : D.z e ≠ 0) :
    factor (D.vertices e).card * (∑ p ∈ D.items e, w p)
      - (∑ i ∈ D.vertices e, c i) ≤ ∑ i ∈ D.vertices e, (s i).rate := by
  let U := D.vertices e
  let a := ∑ i ∈ U, c i
  let k := (U.card:ℝ)
  have h2 : 2 ≤ k := by unfold k U;exact_mod_cast D.active e he
  have hh := sum_le_sum (s := U) fun i hi => (s i).bound hi (D.active e he) (D.width e)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.sum_mul] at hh
  have hfac := (factor_properties (D.active e he)).2.2
  change factor U.card * (k-1) = k at hfac
  change k * (mass ends w U - a) + a ≤ (∑ i ∈ U, (s i).rate) * (k-1) at hh
  change factor U.card * (∑ p ∈ D.items e, w p) - a ≤ ∑ i ∈ U, (s i).rate
  apply le_of_mul_le_mul_right _ (show 0 < k-1 by linarith)
  have hx := mul_le_mul_of_nonneg_left (D.within_mass hw e) (show 0 ≤ k by linarith)
  change _ ≤ k * mass ends w U at hx
  have heq := congrArg (fun y : ℝ => y * ∑ p ∈ D.items e, w p) hfac
  linarith only [hh,hx,heq]

variable [Fintype I] [Fintype E]

theorem discount (s : ∀ i, Charge ends w c K i) (hw : ∀ p, 0 ≤ w p) :
    D.F w - D.B c ≤ D.B c - D.B (remaining s) := by
  have he : D.B c - D.B (remaining s) = D.B (fun i => (s i).rate) := by
    simp only [Demands.B,remaining,mul_sub,sum_sub_distrib,sub_sub_cancel]
  rw [he,D.f_eq,D.b_eq,D.b_eq,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  by_cases hz : D.z e = 0
  · simp [hz]
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (individual D s hw e hz) (D.nonneg e)

theorem one_level (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c K) :
    D.F w - D.B c ≤ D.B c := by
  rw [sub_le_iff_le_add,← two_mul,D.f_eq,D.b_eq,Finset.mul_sum]
  apply sum_le_sum
  intro e _
  by_cases hz : D.z e = 0
  · simp [hz]
  have hn := sum_nonneg (s:=D.items e) (fun p _ => hw p)
  have hh := (mul_le_mul_of_nonneg_right (factor_properties (D.active e hz)).2.1 hn).trans
    (mul_le_mul_of_nonneg_left ((D.within_mass hw e).trans (hb _ (D.width e))) (show (0:ℝ) ≤ 2 by norm_num))
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left hh (D.nonneg e)

end
end Transfer.Short
