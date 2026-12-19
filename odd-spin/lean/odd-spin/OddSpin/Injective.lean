module

public import OddSpin.Joining

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
Cancellation of a common Poisson background. We do not construct its
signed inverse. When the total rate is small the averaging operator is
within distance 1/2 of the identity on bounded functions. Arbitrary
rates follow by splitting into a finite number of small rates.
-/

def shift (r : Rates) (f : Counts → ℝ) (n : Counts) : ℝ :=
  ∫ m, f (n+m) ∂law r

variable {B : ℝ} {f g : Counts → ℝ}

theorem shift_int (hf : ∀ n, |f n| ≤ B) (r : Rates) (n : Counts) :
    Integrable (fun m => f (n+m)) (law r) := by
  apply Integrable.of_bound .of_discrete B
  exact Eventually.of_forall (fun m => (Real.norm_eq_abs _).trans_le (hf _))

theorem shift_bound (hf : ∀ n, |f n| ≤ B) (r : Rates) (n : Counts) :
    |shift r f n| ≤ B := by
  rw [← Real.norm_eq_abs, shift]
  apply (norm_integral_le_integral_norm _).trans
  have hh := integral_mono (shift_int hf r n).norm (integrable_const B)
    (fun m => (Real.norm_eq_abs _).trans_le (hf _))
  simpa using hh

theorem shift_add (hf : ∀ n, |f n| ≤ B) (r s : Rates) :
    shift (r+s) f = shift r (shift s f) := by
  funext n
  have hi := shift_int hf (r+s) n
  rw [law_add] at hi
  unfold shift
  rw [law_add, integral_conv hi]
  simp only [add_assoc]

theorem shift_sub {D : ℝ} (hf : ∀ n, |f n| ≤ B) (hg : ∀ n, |g n| ≤ D) (r : Rates) :
    shift r (fun n => f n - g n) = fun n => shift r f n - shift r g n := by
  funext n
  exact integral_sub (shift_int hf r n) (shift_int hg r n)

theorem one_le_size {m : Counts} (hm : m ≠ 0) : 1 ≤ size m := by
  rcases m with ⟨i,j⟩
  have h : 1 ≤ i+j := by
    change (i,j) ≠ (0,0) at hm
    simp at hm
    omega
  unfold size
  exact_mod_cast h

theorem shift_close (hf : ∀ n, |f n| ≤ B) (r : Rates) (n : Counts) :
    |shift r f n - f n| ≤ 2*B*((r.1:ℝ)+(r.2:ℝ)) := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (hf n)
  have heq : shift r f n - f n = ∫ m, f (n+m) - f n ∂law r := by
    rw [integral_sub (shift_int hf r n) (integrable_const _)]
    simp [shift]
  rw [heq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ m, ‖f (n+m) - f n‖ ∂law r := norm_integral_le_integral_norm _
    _ ≤ ∫ m, 2*B*size m ∂law r := by
      apply integral_mono ((shift_int hf r n).sub (integrable_const (f n))).norm
        ((size_integrable r).const_mul _)
      intro m
      change ‖f (n+m) - f n‖ ≤ 2*B*size m
      by_cases hm : m = 0
      · simp [hm, size]
      rw [Real.norm_eq_abs]
      have h := mul_le_mul_of_nonneg_left (one_le_size hm) (by positivity : 0 ≤ 2*B)
      linarith [abs_sub (f (n+m)) (f n), hf n, hf (n+m)]
    _ = _ := by rw [integral_const_mul, size_mean]

theorem cancel_small (hf : ∀ n, |f n| ≤ B) {r : Rates}
    (hr : (r.1:ℝ)+(r.2:ℝ) ≤ 1/4) (hz : ∀ n, shift r f n = 0) :
    ∀ n, f n = 0 := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (hf 0)
  have q (k : ℕ) : ∀ n, |f n| ≤ B * (1/2)^k := by
    induction k with
    | zero => simpa using hf
    | succ k h =>
      intro n
      have hh := shift_close h r n
      rw [hz, zero_sub, abs_neg] at hh
      rw [pow_succ]
      have hhr := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * (B * (1/2)^k))
      linarith
  intro n
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  rw [mul_zero] at ht
  exact abs_nonpos_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun k => q k n))

theorem cancel_zero (hf : ∀ n, |f n| ≤ B) (r : Rates) (hz : ∀ n, shift r f n = 0) :
    ∀ n, f n = 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4*((r.1:ℝ)+(r.2:ℝ)))
  have hp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  let s : Rates := (r.1/k,r.2/k)
  have hs : (s.1:ℝ)+(s.2:ℝ) ≤ 1/4 := by
    simp only [s, NNReal.coe_div, NNReal.coe_natCast]
    rw [← add_div, div_le_iff₀ hp]
    linarith
  have he : k • s = r := by
    ext <;> simp only [s, Prod.smul_fst, Prod.smul_snd, NNReal.coe_nsmul,
      NNReal.coe_div, NNReal.coe_natCast] <;> rw [nsmul_eq_mul] <;> field_simp
  rw [← he] at hz
  clear hk hp he
  clear_value s
  induction k with
  | zero =>
    rw [zero_smul] at hz
    exact cancel_small hf (by simp : ((((0:Rates).1):ℝ)+((0:Rates).2:ℝ)) ≤ 1/4) hz
  | succ k ih =>
    rw [succ_nsmul', shift_add hf] at hz
    exact ih (cancel_small (shift_bound hf _) hs hz)

theorem shift_injective {D : ℝ} (hf : ∀ n, |f n| ≤ B) (hg : ∀ n, |g n| ≤ D)
    (r : Rates) (he : shift r f = shift r g) : f = g := by
  have hh (n : Counts) : |f n - g n| ≤ B+D := (abs_sub _ _).trans (add_le_add (hf n) (hg n))
  have hz : ∀ n, shift r (fun n => f n - g n) n = 0 := by
    rw [shift_sub hf hg, he]
    simp
  funext n
  exact sub_eq_zero.mp (cancel_zero hh r hz n)

end
end OddSpin.Join
