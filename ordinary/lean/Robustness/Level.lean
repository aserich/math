module
public import Robustness.Discount

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Transfer with distinct pairs, including graphs with parallel items.
At width three, four levels test sets of size at most thirty-one. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}
variable [DecidableEq P] {E : Type*} (D : Demands E ends K)
variable [Fintype I] [Fintype E]

def allowance (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => 2 * allowance K r + K - 2

theorem formula (hk : 2 ≤ K) (r : ℕ) :
    allowance K r + K = (K-1)*2^r + 2 := by
  induction r with
  | zero => rw [allowance,pow_zero,mul_one];omega
  | succ r ih => rw [allowance,pow_succ,← mul_assoc];omega

theorem enough (hk : 2 ≤ K) (r : ℕ) : K ≤ allowance K (r+1) := by
  have hr := formula hk r
  have hp := Nat.mul_le_mul_left (K-1) (show 1 ≤ 2^r from Nat.one_le_pow _ _ (by decide))
  rw [allowance]
  omega

theorem inductive_bound (hk : 2 ≤ K) (pair : Pairs ends w) (bal : D.Balanced)
    (r : ℕ) (simpw : Simple ends w) (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c (allowance K (r+1))) :
    ((r:ℝ)+1) * (D.F w - D.B c) ≤ D.B c := by
  induction r generalizing w c with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul]
    exact one_level D hw (by simpa only [allowance,Nat.mul_one,Nat.add_sub_cancel_left] using hb)
  | succ r ih =>
    have hM := enough hk (r+1)
    let s (i : I) := Classical.choice (charges hw hb (by omega) hM i)
    have hs := discount D s hw
    have hn := residual_nn s pair simpw hw hb hM
    have hp := preserve s hk pair hw (M:=allowance K (r+1)) hb
    have hi := ih (pair.weaken (residual_le s)) (simpw.weaken (residual_le s)) hn hp
    have hu : D.F w - D.B c ≤ D.F (residual s) - D.B (remaining s) := improve s bal
    rw [Nat.cast_succ]
    linarith only [hs,hi,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (r:ℝ)+1)]

theorem transfer (hk : 2 ≤ K) (pair : Pairs ends w) (bal : D.Balanced)
    {r : ℕ} (hr : 0 < r) (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c (allowance K r)) :
    (r:ℝ) * (D.F w - D.B c) ≤ D.B c := by
  obtain ⟨u,hn,hs,hpair,eq,le⟩ := consolidate ends D.X hw
  have hu : Budget ends u c (allowance K r) := by
    intro U hU
    rw [eq]
    exact hb U hU
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have ht := inductive_bound D hk (hpair pair) bal m hs hn hu
  rw [Nat.cast_succ]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le le_rfl) (by positivity)) ht

theorem thirty_one (hk : K = 3) (pair : Pairs ends w) (bal : D.Balanced)
    (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c 31) : D.F w ≤ (5/4)*D.B c := by
  subst K
  have ht := transfer D (by decide) pair bal (r:=4) (by decide) hw hb
  norm_num at ht
  linarith only [ht]

end
end Transfer.Short
