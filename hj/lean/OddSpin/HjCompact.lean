module

public import OddSpin.HjPaths

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {K : ℕ} [NeZero K] {b : ℝ}

omit [NeZero K] in
lemma avg_nn (q : PointK K) (i : Fin 3) : 0 ≤ avgK (diagonal q) i := by
  apply div_nonneg (Finset.sum_nonneg fun j _ => diag_nn q j i) (Nat.cast_nonneg _)

lemma final_nn (q : PointK K) : 0 ≤ finalK (diagonal q) := diag_nn q _ _

def radius (b : ℝ) (q : PointK K) := 1 + rho b*avgK (diagonal q) 0 +
  rho b*avgK (diagonal q) 1 + finalK (diagonal q)

lemma radius_cts (b : ℝ) : Continuous (radius (K:=K) b) :=
  ((continuous_const.add (continuous_const.mul (avg_cts 0))).add
    (continuous_const.mul (avg_cts 1))).add final_cts

lemma diagonal_bound (hb : Small b) (q : PointK K) (i : Fin 3) :
    rho b * diagonal q (lastK K) i ≤ K*radius b q := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast NeZero.pos K
  have hh (t : Fin 3) : rho b*diagonal q (lastK K) t ≤ K*(rho b*avgK (diagonal q) t) := by
    have hu := Finset.single_le_sum (f:=fun r => diagonal q r t)
      (fun r _ => diag_nn q r t) (Finset.mem_univ (lastK K))
    rw [avgK,mul_left_comm (K:ℝ),mul_div_cancel₀ _ (show (K:ℝ) ≠ 0 by linarith)]
    exact mul_le_mul_of_nonneg_left hu hb.rho_pos.le
  have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (mul_nonneg hb.rho_pos.le (avg_nn q 0))
  have hr := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (mul_nonneg hb.rho_pos.le (avg_nn q 1))
  have hz := mul_le_mul_of_nonneg_right (hb.rho_one.trans hk) (final_nn q)
  have he := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (final_nn q)
  unfold radius
  fin_cases i
  · linarith! [hh 0]
  · linarith! [hh 1]
  · unfold finalK at *; linarith!

lemma entry_bound (C : Stack K) (j : Fin K) (i l : Fin 3) :
    (C j i l)^2 ≤ 2 * diagonal (present C) (lastK K) i := by
  rw [path_diag]
  have hi : C j i l ^ 2 ≤ varRow (C j i) :=
    Finset.single_le_sum (f:=fun r => (C j i r)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  have he := Finset.single_le_sum (f:=fun r => (varRow (C r i):ℝ)/2)
    (fun _ _ => by positivity) (Finset.mem_Iic.mpr (le_lastK j))
  linarith

theorem radius_compact (hb : Small b) (R : ℝ) :
    IsCompact {q : PointK K | radius b q ≤ R} := by
  let S := {C : Stack K | radius b (present C) ≤ R}
  have hc : IsClosed S := isClosed_le ((radius_cts b).comp present_cts) continuous_const
  have hs : IsCompact S := by
    apply (isCompact_closedBall (0 : Stack K) (√(2*K*R/rho b))).of_isClosed_subset hc
    intro C hC
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro j
    rw [pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro l
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hb.rho_pos]
    have ha := mul_le_mul_of_nonneg_left (entry_bound C j i l) hb.rho_pos.le
    have hd := diagonal_bound hb (present C) i
    have hx : radius b (present C) ≤ R := hC
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) K)]
  have he : {q : PointK K | radius b q ≤ R} = present '' S := by
    exact (Set.image_preimage_eq _ (show Function.Surjective (present (K:=K)) by
      rintro ⟨_,C,rfl⟩;exact ⟨C,rfl⟩)).symm
  rw [he];exact hs.image present_cts

end
end OddSpin.HJ

