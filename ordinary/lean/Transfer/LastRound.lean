module
public import Transfer.Symmetric

@[expose] public section
namespace Transfer
open Finset
noncomputable section
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K : ℕ}
    {X : P → ℝ} {Y : I → ℝ} {h : ℝ}

/-- Start the induction with the singleton test. No demand has to
be priced once all the rounds have been taken. -/
theorem singleton_finish (hk : 1 ≤ K) (hh : 0 ≤ h) (hy : ∀ i, 0 ≤ Y i)
    (bal : ∀ p i, i ∈ ends p → X p ≤ Y i) (hc : Control ends K X Y h)
    (r : ℕ) (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c (K^r)) :
    (r:ℝ) * ((∑ p, X p*w p) - ∑ i, Y i*c i) ≤
         h * (colors K : ℝ) * ∑ i, Y i*c i := by
  induction r generalizing w c with
  | zero =>
    have hp := vertex_nonneg hw hb (by simp)
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hy i) (hp i))
  | succ r ih =>
    rw [pow_succ'] at hb
    obtain ⟨s,hs⟩ := choose_round hk (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)) hw hb hc hh
    have hu := ih (s.nonneg hw) (s.preserve hk hw hb)
    have hv := mul_le_mul_of_nonneg_left (s.progress bal) (Nat.cast_nonneg (α:=ℝ) r)
    rw [Nat.cast_succ]
    linarith only [hs,hu,hv]

namespace Demands
variable {E : Type*} [Fintype E] [DecidableEq P] (D : Demands E ends K)

/-- Lemma 4, with tests through K^r and the stated coefficient 2K−1. -/
theorem local_transfer (bal : D.Balanced) (hk : 2 ≤ K) {r : ℕ} (hr : 0 < r)
    (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c (K^r)) :
    (r:ℝ) * (D.F w - D.B c) ≤ (2*K-1:ℝ) * D.B c ∧
    ∀ κ : ℝ, 2*K-1 ≤ (r:ℝ)*κ → D.F w ≤ (1+κ) * D.B c := by
  have hn : (colors K:ℝ) = 2*K-1 := by
    unfold colors
    rw [Nat.cast_sub (by omega : 1 ≤ 2*K),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have ha := singleton_finish (by omega : 1 ≤ K) zero_le_one D.y_nonneg bal D.control r hw hb
  rw [one_mul,hn] at ha
  change (r:ℝ) * (D.F w - D.B c) ≤ (2*K-1:ℝ) * D.B c at ha
  refine ⟨ha,fun κ hκ => ?_⟩
  have hnn : 0 ≤ D.B c := sum_nonneg fun i _ =>
    mul_nonneg (D.y_nonneg i) (vertex_nonneg hw hb (Nat.pow_pos (by omega)) i)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : 0 < (r:ℝ))
  linarith only [ha, mul_le_mul_of_nonneg_right hκ hnn]
end Demands
end
end Transfer
