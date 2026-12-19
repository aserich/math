module

public import Transfer.Main
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The transfer theorem is independent of the origin of the evidence,
the particular LP and the noise law. -/

namespace Transfer
open Finset
noncomputable section

def factor (k : ℕ) : ℝ := (k:ℝ) / ((k:ℝ)-1)

theorem factor_properties {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ factor k ∧ factor k ≤ 2 ∧ factor k * ((k:ℝ)-1) = (k:ℝ) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)-1 := by linarith
  exact ⟨div_nonneg (by positivity) hp.le, (div_le_iff₀ hp).mpr (by linarith),
    div_mul_cancel₀ _ hp.ne'⟩

structure Demands {I P : Type*} (E : Type*) (ends : P → Finset I) (K : ℕ) where
  vertices : E → Finset I
  items : E → Finset P
  z : E → ℝ
  nonneg : ∀ e, 0 ≤ z e
  active : ∀ e, z e ≠ 0 → 2 ≤ (vertices e).card
  width : ∀ e, (vertices e).card ≤ K
  contained : ∀ e p, p ∈ items e → ends p ⊆ vertices e

namespace Demands
variable {I P E : Type*} [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype P] [Fintype E]
    {ends : P → Finset I} {K : ℕ} (D : Demands E ends K)

def X (p : P) : ℝ := ∑ e, if p ∈ D.items e then D.z e * factor (D.vertices e).card else 0
def Y (i : I) : ℝ := ∑ e, if i ∈ D.vertices e then D.z e else 0
def F (w : P → ℝ) := ∑ p, D.X p * w p
def B (c : I → ℝ) := ∑ i, D.Y i * c i

/-- A sufficient condition for high multiplicities. It compares total
usage at *each* endpoint with the weighted demand on an individual item. -/
def Balanced : Prop := ∀ p i, i ∈ ends p → D.X p ≤ D.Y i

omit [DecidableEq P] [Fintype I] [Fintype P] in
theorem y_nonneg (i : I) : 0 ≤ D.Y i := by
  unfold Y
  exact sum_nonneg fun e _ => by split <;> simp [D.nonneg]

omit [DecidableEq I] [Fintype I] in
theorem f_eq (w : P → ℝ) :
    D.F w = ∑ e, D.z e * (factor (D.vertices e).card * ∑ p ∈ D.items e, w p) := by
  simp only [F,X,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [ite_mul,zero_mul,mul_assoc,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]

omit [DecidableEq P] [Fintype P] in
theorem b_eq (c : I → ℝ) :
    D.B c = ∑ e, D.z e * (∑ i ∈ D.vertices e, c i) := by
  simp only [B,Y,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]

variable {w : P → ℝ} {c : I → ℝ}

omit [DecidableEq P] [Fintype I] [Fintype E] in
theorem within_mass (hw : ∀ p, 0 ≤ w p) (e : E) :
    ∑ p ∈ D.items e, w p ≤ mass ends w (D.vertices e) := by
  rw [mass,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr ⟨mem_univ _,D.contained e p hp⟩)
    (fun p _ _ => hw p)

omit [DecidableEq P] [Fintype I] [Fintype E] in
theorem region_bound {b : I → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hb : ∀ i, 0 ≤ b i)
    (hl : Local ends K w c b) (e : E) (he : D.z e ≠ 0) :
    factor (D.vertices e).card * (∑ p ∈ D.items e, w p)
      - (∑ i ∈ D.vertices e, c i) ≤ ∑ i ∈ D.vertices e, b i := by
  let U := D.vertices e
  let a := ∑ i ∈ U, c i
  let k := (U.card:ℝ)
  have h2 : 2 ≤ k := by unfold k U; exact_mod_cast D.active e he
  have hh := sum_le_sum (s := U) fun i hi => hl U i hi (D.width e)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have ht : 0 ≤ ∑ i ∈ U, b i := sum_nonneg fun i _ => hb i
  have hfac := (factor_properties (D.active e he)).2.2
  change factor U.card * (k - 1) = k at hfac
  change k * (mass ends w U - a) + a ≤ ∑ i ∈ U, b i at hh
  change factor U.card * (∑ p ∈ D.items e, w p) - a ≤ ∑ i ∈ U, b i
  apply le_of_mul_le_mul_right _ (show 0 < k-1 by linarith)
  have hx := mul_le_mul_of_nonneg_left (D.within_mass hw e) (show 0 ≤ k by linarith)
  change _ ≤ k * mass ends w U at hx
  have heq := congrArg (fun y : ℝ => y * ∑ p ∈ D.items e, w p) hfac
  linarith only [hh,hx,heq,mul_nonneg (show 0 ≤ k-2 by linarith) ht]

theorem control : Control ends K D.X D.Y 1 := by
  intro u v b hw hb hl
  rw [one_mul]
  change D.F u - D.B v ≤ D.B b
  rw [D.f_eq,D.b_eq,D.b_eq,← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases hz : D.z e = 0
  · simp [hz]
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (D.region_bound hw hb hl e hz) (D.nonneg e)

/-- The original regional multipliers, with any endpoint arities. -/
theorem bound (bal : D.Balanced) (hk : 1 ≤ K)
    {r : ℕ} (hr : 0 < r) (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c (K^(r+1))) :
    D.F w ≤ (1+(colors K:ℝ)/r)*D.B c := by
  simpa only [one_mul,F,B] using
    transfer_bound hk zero_le_one D.y_nonneg bal D.control hr hw hb

theorem three (bal : D.Balanced) (hk : K=3) (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c (3^215)) : D.F w ≤ (1+6*(1/256:ℝ))*D.B c := by
  subst K
  have h := D.bound bal (by decide) (r := 214) (by decide) hw hb
  have hc : 0 ≤ D.B c :=
    sum_nonneg fun i _ => mul_nonneg (D.y_nonneg i) (vertex_nonneg hw hb (by decide) i)
  have hh : (1+(colors 3:ℝ)/214) ≤ 1 + 6*(1/256:ℝ) := by norm_num [colors]
  exact h.trans (mul_le_mul_of_nonneg_right (by simpa using hh) hc)

end Demands
end
end Transfer

