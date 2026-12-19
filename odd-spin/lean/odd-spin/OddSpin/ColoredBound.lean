module
public import OddSpin.PairStep

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Tree estimates in the two norms

In the integrated bound the dual test is pulled back to a larger
array at each new attachment. Its RMS therefore does not grow. -/

variable {n j : ℕ} {T : Shape} {ms : List ℝ} {F : Observable} {A : Team} {v : Shape → ℝ}
  {C : ℝ}

lemma coeff_count (A : Team) {f : ℕ → ℝ} {z : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ Finset.range n \ A, |f i| ≤ cap j (n+1) 0 * C)
    (hz : |z| ≤ cap j (n+1) 0 * C) :
    ((j:ℝ)+1)⁻¹ * |(∑ i ∈ Finset.range n \ A, f i) - n*z| ≤ cap (j+1) n 0 * C := by
  have hnn := mul_nonneg (cap_pos j (n+1) 0) hC
  have hb : (↑(Finset.range n \ A).card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset (s:=Finset.range n)
      (t:=A))).trans_eq (Finset.card_range _)
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans (le_trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h))
    (show |(n:ℝ)*z| ≤ n*(cap j (n+1) 0*C) by rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]; gcongr)) ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have ht : cap j (n+1) (0+1) = 2*cap j (n+1) 0 := by unfold cap; ring
  have hl := cap_succ j n 0
  rw [ht] at hl
  have hn : 0 ≤ (n:ℝ)*(cap j (n+1) 0*C) := mul_nonneg (by positivity) hnn
  nlinarith only [mul_le_mul_of_nonneg_right hb hnn,
    mul_le_mul_of_nonneg_right hl hC,hn]

lemma paired_bound (hf : Known ms F) (hC : 0 ≤ C)
    (hb : ∀ l B, smallSet l B → B.card = A.card+j → rms (law l) (F l B) ≤ C)
    (hn : 0<n) (hs : smallSet n A) (hv : Test v) :
    |pairU n v (coef F j n A)| ≤ cap j n 0 * (rms (law n) v * C) := by
  induction j generalizing n A v with
  | zero =>
    refine (cs (law n) hv (hf _ _ hs).test).trans ?_
    simpa [cap] using mul_le_mul_of_nonneg_left (hb n A hs rfl) (rms_nn (law n) v)
  | succ j ih =>
    rw [pair_coef,pair_step hn hv (hf.coef j) hs,abs_mul,abs_of_pos (by positivity : 0 < ((j:ℝ)+1)⁻¹)]
    have hc := mul_nonneg (rms_nn (law n) v) hC
    refine coeff_count A hc (fun i hi => ?_) ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_more j n _) hc)
      apply ih _ hn (oldSmall hs hi) hv
      intro l B hB he
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2] at he
      exact hb l B hB (by omega)
    · have hl := initial (Nat.le_succ n)
      rw [← rms_preserve hv hl]
      apply ih _ (Nat.succ_pos _) (insert_small hs) (hv.comp hl.measurable)
      intro l B hB he
      rw [new_card hs] at he
      exact hb l B hB (by omega)

lemma each_bound (hC : 0 ≤ C)
    (hb : ∀ l B, smallSet l B → B.card = A.card+j → ∀ U, Good l U → |F l B U| ≤ C)
    (hs : smallSet n A) (h : Good n T) :
    |coef F j n A T| ≤ cap j n 0 * C := by
  induction j generalizing n A T with
  | zero => simpa [cap,coef] using hb n A hs rfl T h
  | succ j ih =>
    rw [coef,abs_mul,abs_of_pos (by positivity : 0 < ((j:ℝ)+1)⁻¹),
      inv_mul_le_iff₀ (by positivity)]
    refine (stepBound h (mul_nonneg (cap_pos j (n+1) 0) hC) ?_ ?_).trans ?_
    · intro i hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_more j n _) hC)
      apply ih _ (oldSmall hs hi) h
      intro l B hB he
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2] at he
      exact hb l B hB (by omega)
    · intro U hU
      apply ih _ (insert_small hs) hU
      intro l B hB he
      rw [new_card hs] at he
      exact hb l B hB (by omega)
    have hl := cap_succ j n 0
    rw [show cap j (n+1) (0+1) = 2*cap j (n+1) 0 by unfold cap; ring] at hl
    nlinarith only [mul_le_mul_of_nonneg_right hl hC,
      show 0 ≤ n * (cap j (n+1) 0*C) from mul_nonneg (by positivity)
        (mul_nonneg (cap_pos ..) hC)]


end
end OddSpin.Layer
