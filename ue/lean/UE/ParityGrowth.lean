module
public import UE.MarkedParity
public import UE.CubicBounds

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


namespace Parity

def remainder (k n : ℕ) :=
  (logFact (k*n) - ((k*n:ℕ) * log ((k*n:ℕ):ℝ) - (k*n:ℕ))) / (n:ℝ)

theorem remainder_zero (k : ℕ) : Tendsto (remainder k) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp size_top
  have hu : Tendsto (fun n : ℕ => (1 + log ((k:ℝ)+1)) / (n:ℝ) + log n / n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)+log ((k:ℝ)+1))).div_atTop size_top |>.add ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => div_nonneg (sub_nonneg.mpr (fact_lo _)) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : log ((k*n:ℕ)+1 : ℝ) ≤ log ((k:ℝ)+1) + log n := by
    rw [← log_mul (by positivity) (by linarith)]
    apply log_le_log (by positivity)
    rw [Nat.cast_mul]
    linarith
  rw [remainder, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [fact_hi' (k*n)]) (by positivity)

theorem log_choose_ten (n : ℕ) (hn : 0 < n) :
    log ((10*n).choose n : ℝ) / n =
    log ((10:ℝ)^10 / 9^9) + remainder 10 n - remainder 9 n - remainder 1 n := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 10*n by omega)
  rw [show 10*n - n = 9*n by omega] at hc
  have hpos : (0:ℝ) < ((10*n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hl : log ((10*n).choose n:ℝ) + logFact n + logFact (9*n) = logFact (10*n) := by
    unfold logFact
    rw [← log_mul hpos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne',
      ← log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos (9*n))).ne',
      ← Nat.cast_mul, ← Nat.cast_mul,hc]
  rw [show log ((10*n).choose n:ℝ) = logFact (10*n) - logFact (9*n) - logFact n by linarith,
    log_div (by positivity) (by positivity), log_pow, log_pow]
  simp only [remainder,one_mul,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by norm_num : (10:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0),
    log_mul (by norm_num : (9:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
  field_simp
  ring


theorem slice_limit :
    Tendsto (fun n => (varianceInput n) ^ (1 / (n:ℝ))) atTop (𝓝 ((21:ℝ)^9/5^17)) ∧
      1 < (21:ℝ)^9/5^17 := by
  let R := (21:ℝ)^9/5^17
  have hr : R = (2:ℝ)⁻¹^10 * ((10:ℝ)^10 / 9^9) * (1+(4/5:ℝ)^3)^9 := by
    norm_num [R]
  refine ⟨?_,by norm_num⟩
  have ht := (((tendsto_const_nhds (x := log R)).add (remainder_zero 10)).sub
    (remainder_zero 9)).sub (remainder_zero 1) |>.rexp
  rw [add_zero,sub_zero,sub_zero,exp_log (by unfold R; positivity)] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : (0:ℝ) < ((10*n).choose n:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold varianceInput
  rw [rpow_def_of_pos (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), pow_mul, pow_mul,
    log_pow _ n,log_pow _ n,hr,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  congr 1
  rw [show log ((10*n).choose n:ℝ) = _ from (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mp
    (log_choose_ten n hn)]
  field_simp
  ring

theorem subcritical_growth (hz : 0 < z) (he : truncMean z = 3) :
    9 / 10 < density 3 z ∧ ∃ q : ℝ, 1 < q ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V], Fintype.card V = 10*n →
        q^n ≤ (game (fair 3) V (9*n)).E (fun X => normalized (fair 3) X ^ 2) := by
  have hh := Predicate.intermediate hz he
  refine ⟨by exact lt_trans (by norm_num) (hh.2.2.1.trans hh.2.2.2.1), ?_⟩
  obtain ⟨q,hq,hq'⟩ := exists_between slice_limit.2
  refine ⟨q,hq,?_⟩
  filter_upwards [slice_limit.1.eventually (lt_mem_nhds hq'),eventually_gt_atTop 0] with n h hn
  intro V _ _ _ hV
  refine le_trans ?_ (untruncated hV)
  have hc : (0:ℝ) < ((10*n).choose n:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hv : 0 < varianceInput n := by unfold varianceInput; positivity
  apply (rpow_le_rpow_iff (by positivity : 0 ≤ q^n) hv.le (by positivity : 0 < 1 / (n:ℝ))).mp
  rw [← rpow_natCast, ← rpow_mul (by linarith : 0 ≤ q), mul_one_div_cancel (by positivity),
    rpow_one]
  exact le_of_lt h

end Parity

