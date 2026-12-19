module

public import Transfer.Preserve

@[expose] public section

namespace Transfer
open Finset
noncomputable section
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ}
    {X : P → ℝ} {Y : I → ℝ} {h : ℝ}

/-- One local comparison per rooted region. -/
def Local (ends : P → Finset I) (K : ℕ) (w : P → ℝ) (c b : I → ℝ) : Prop :=
  ∀ (U : Finset I) (i : I), i ∈ U → U.card ≤ K →
    mass ends w U - (∑ j ∈ U, c j) + c i ≤ b i

/-- This simple accounting implication will be proved separately for
anchored demands and for the Gaussian LP with symmetric multipliers. -/
def Control (ends : P → Finset I) (K : ℕ) (X : P → ℝ) (Y : I → ℝ) (h : ℝ) : Prop :=
  ∀ (u : P → ℝ) (v b : I → ℝ), (∀ p, 0 ≤ u p) → (∀ i, 0 ≤ b i) → Local ends K u v b →
    (∑ p, X p*u p) - (∑ i, Y i*v i) ≤ h * ∑ i, Y i*b i

theorem choose_round (hk : 1 ≤ K) (hM : K ≤ M) (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c M) (hc : Control ends K X Y h) (hh : 0 ≤ h) :
    ∃ s : Round ends w c K,
      (∑ p, X p*w p) - (∑ i, Y i*c i) ≤ h * (colors K : ℝ) *
       ((∑ i, Y i*c i) - ∑ i, Y i*s.remaining i) := by
  let t (i : I) := Classical.choice (payments hw hb hk hM i)
  obtain ⟨J,hj,ha⟩ := robust_set (fun i => (t i).set) (fun i => (t i).mem)
    (fun i => (t i).size) hk (fun i => Y i * ∑ p, (t i).pay p)
  let s : Round ends w c K := ⟨t,J,hj⟩
  refine ⟨s,?_⟩
  have hloc : Local ends K w c s.bill := fun U i hi hu => (t i).dominates U hi hu
  rw [s.saved Y,mul_assoc]
  exact (hc w c s.bill hw s.bill_nn hloc).trans (mul_le_mul_of_nonneg_left ha hh)

/-- Radius K^(r+1) suffices for additive error h(2K-1)B/r. -/
theorem transfer (hk : 1 ≤ K) (hh : 0 ≤ h) (hy : ∀ i, 0 ≤ Y i)
    (bal : ∀ p i, i ∈ ends p → X p ≤ Y i)
    (hc : Control ends K X Y h)
    (r : ℕ) (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c (K^(r+1))) :
    (r:ℝ) * ((∑ p, X p*w p) - ∑ i, Y i*c i) ≤
         h * (colors K : ℝ) * ∑ i, Y i*c i := by
  induction r generalizing w c with
  | zero =>
    have hcp := vertex_nonneg hw hb (show 1 ≤ K^(0+1) by simpa)
    have hnn : 0 ≤ ∑ i, Y i*c i := sum_nonneg fun i _ => mul_nonneg (hy i) (hcp i)
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) hnn
  | succ r ih =>
    rw [pow_succ'] at hb
    have hm : K ≤ K * K^(r+1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)
    obtain ⟨s,hs⟩ := choose_round hk hm hw hb hc hh
    have ht := ih (s.nonneg hw) (s.preserve hk hw hb)
    have hi := mul_le_mul_of_nonneg_left (s.progress bal) (Nat.cast_nonneg (α := ℝ) r)
    rw [Nat.cast_succ]
    linarith only [hs,ht,hi]

theorem transfer_bound (hk : 1 ≤ K) (hh : 0 ≤ h) (hy : ∀ i, 0 ≤ Y i)
    (bal : ∀ p i, i ∈ ends p → X p ≤ Y i)
    (hc : Control ends K X Y h)
    {r : ℕ} (hr : 0 < r) (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c (K^(r+1))) :
    (∑ p, X p*w p) ≤ (1+h*(colors K:ℝ)/r) * ∑ i, Y i*c i := by
  have ht := transfer hk hh hy bal hc r hw hb
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hp,mul_comm]
  exact ht

end
end Transfer

