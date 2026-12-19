module
public import OddSpin.PoissonStar
import OAI.Probability.DilutedSpin.MarkedPoisson
import OAI.Probability.DilutedSpin.ConvexBounds

public section
open MeasureTheory ProbabilityTheory
namespace OddSpin.Layer
open scoped NNReal
open OAI.DilutedSpinGlass

/-! # Removing the fluctuations in the number of marks -/

lemma increments {f : ℕ → ℝ} {b : ℝ}
    (h : ∀ n, |f (n+1) - f n| ≤ b) (n m : ℕ) :
    |f n - f m| ≤ b*|(n : ℝ)-(m : ℝ)| := by
  wlog hn : m ≤ n generalizing n m
  · rw [abs_sub_comm, abs_sub_comm (n:ℝ)]
    exact this m n (le_of_not_ge hn)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn))]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    calc
      _ ≤ |f (n+1)-f n| + |f n - f m| := abs_sub_le _ _ _
      _ ≤ b+b*(n-m:ℝ) := add_le_add (h n) ih
      _ = _ := by push_cast; ring

theorem count_error {n : ℕ} {r : ℝ≥0} (hr : (r:ℝ) = n)
    {f : ℕ → ℝ} {b : ℝ} (h : ∀ n, |f (n+1)-f n| ≤ b) :
    |(∫ k, f k ∂poissonMeasure r) - f n| ≤ b*Real.sqrt n := by
  have hb := (abs_nonneg _).trans (h 0)
  have hi := (poisson_memLp_lipschitz r hb (increments h)).integrable (by norm_num)
  have hn : MemLp (fun k : ℕ => (k:ℝ)) 2 (poissonMeasure r) :=
    poisson_memLp_lipschitz r zero_le_one (fun _ _ => by simp)
  have hc := hn.sub (memLp_const (r:ℝ))
  have hcs : (∫ k : ℕ, |(k:ℝ)-r| ∂poissonMeasure r) ≤ Real.sqrt r := by
    simpa only [Pi.sub_apply,poisson_variance] using integral_abs_le_sqrt_sq (poissonMeasure r) hc
  have hi' := ((hc.integrable (by norm_num)).abs).const_mul b
  rw [← hr, ← show (∫ _ : ℕ, f n ∂poissonMeasure r) = f n by simp, ← integral_sub hi (integrable_const _)]
  apply abs_integral_le_integral_abs.trans
  refine le_trans (integral_mono ((hi.sub (integrable_const (f n))).abs) hi' ?_) ?_
  · intro k
    simp only [Pi.sub_apply, hr]
    exact increments h k n
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcs hb

end OddSpin.Layer
