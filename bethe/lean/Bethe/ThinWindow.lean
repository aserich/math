module
public import Bethe.Selector

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n m r i j R s d k : ℕ} {v : T.V}
    {a b c W t δ ε p q : ℝ} (L : T.Timing)

namespace Omit
variable {A B : T.Omit N}

theorem drift_le (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (R : ℕ) :
    R * A.drift B c W ≤ (B.fieldSum c W - A.fieldSum c W) + R*(A.switched B).penalty R := by
  let Z := A.switched B
  let f := A.change B c W (A.win c W) (B.win c W)
  have H := progress hab hc hW hf
  have he (v : T.V) (i : ℕ) :
      A.gap B c W v i ≤ Z.pulse f R 0 v i + Z.loss R v i := by
    change (if Z.use v i then f v i else 0) ≤ _
    rw [Mask.pulse,Z.wave_zero,Mask.loss]
    by_cases hz : Z.use v i
    · by_cases hh : Z.clear (2*R+1) v i
      · simp [hz,hh]
      simpa only [hz,hh,true_and,ite_true,ite_false,not_false_eq_true,zero_add] using (H.unit v i).2
    simp [hz]
  have hi := H.pulse_int hf R 0
  have hj := Z.loss_int hf R
  have hd : A.drift B c W ≤ Z.power f R 0 + Z.penalty R := by
    rw [Mask.power,Mask.penalty,← integral_add hi hj]
    refine integral_mono (gap_int hab hc hW hf) (hi.add hj) fun v => ?_
    simp only [star,← sum_add_distrib]
    exact sum_le_sum fun i _ => he v i
  have hh := H.budget hf R
  rw [integral_sub' (B.depth_int hc hW hf (B.win_trial hc hW))
    (A.depth_int hc hW hf (A.win_trial hc hW))] at hh
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg R)).trans ?_
  rw [mul_add]
  exact add_le_add hh le_rfl

end Omit
namespace Timing

theorem drift_sum (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (ha : 0 < a) (N R m : ℕ) :
    let A := fun i => L.stage N (line a m i)
    R*(∑ i ∈ range (m+1), (A i).drift (A (i+1)) c W) ≤
      2*Omit.limitField T c W + R*(∑ i ∈ range (m+1), (L.epoch N a m i).penalty R) := by
  intro A
  have hh := sum_le_sum (s:=range (m+1)) (fun i _ =>
    Omit.drift_le (L.ordered N ((line_mono ha m) (Nat.lt_succ_self i)).le) hc hW hf R)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_range_sub (fun i => (A i).fieldSum c W)] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  linarith only [(abs_le.mp ((A (m+1)).field_bound hc hW hf)).2,
    (abs_le.mp ((A 0).field_bound hc hW hf)).1]

theorem small_drift (hr : L.Regular) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (ha : 0 < a) (hε : 0 < ε) (N : ℕ) :
    ∃ p q, a ≤ p ∧ p < q ∧ q ≤ 2*a ∧
      (L.stage N p).drift (L.stage N q) c W ≤ (q-p)*ε := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max 0 (2*Omit.limitField T c W/(a*ε/2)))
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hR
  have he := (div_lt_iff₀ (by positivity)).mp hr₂
  obtain ⟨m,hm⟩ := ((L.penalty_lim hr hf ha N R).eventually_lt_const
    (show 0 < a*ε/2 by positivity)).exists
  let A := fun i => L.stage N (line a m i)
  have ht : ∑ i ∈ range (m+1), (A i).drift (A (i+1)) c W ≤ a*ε := by
    apply le_of_mul_le_mul_left _ hr₁
    refine (L.drift_sum hc hW hf ha N R m).trans ?_
    linarith only [he,mul_lt_mul_of_pos_left hm hr₁]
  obtain ⟨i,hi,hi'⟩ := exists_min_image (range (m+1))
    (fun i => (A i).drift (A (i+1)) c W) (nonempty_range_iff.mpr (by omega))
  refine ⟨line a m i,line a m (i+1),?_,line_mono ha m (Nat.lt_succ_self _),?_,?_⟩
  · exact (line_start a m).symm.trans_le ((line_mono ha _).monotone (Nat.zero_le _))
  · exact ((line_mono ha m).monotone (Nat.succ_le_of_lt (mem_range.mp hi))).trans_eq (line_stop _ _)
  have hh := (sum_le_sum (s:=range (m+1)) hi').trans ht
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hh
  rw [line_step,stride,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact hh

end Timing
end
end Bethe.Tree
