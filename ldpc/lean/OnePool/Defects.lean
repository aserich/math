module
public import OnePool.Secants
public import OnePool.BinaryEntropy

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

theorem bit_entropy (p : Bias) : entropy p = log 2 - divFair (mag p) := by
  have hp : p true + p false = 1 := by simpa using p.one
  rw [← fair_identity,entropy,Selection.Dist.E,Fintype.sum_bool,hNat,mag_def,
    show (1+(p false-p true))/2 = p false by linarith,
    show 1 - p false = p true by linarith]
  ring

theorem ones : HasSum coeff (log 2) := by
  simpa only [pow_zero,mul_one,checkCost_zero] using cost_series 0 (pureLaw fair)

theorem entropy_series (y : Belief) :
    HasSum (fun i => coeff i * (1 - m₂ y i)) (av y entropy) := by
  have hh : entropy (S:=Bool) = fun p => log 2 - divFair (mag p) := funext bit_entropy
  rw [hh,av_sub (g:=fun p => divFair (mag p)) y continuous_const (divFair_ct.comp mag_ct),av_const]
  exact (ones.sub (averaged (av_mean y) mag_ct mag_bound)).congr_fun fun i => by
    rw [mul_sub,mul_one];rfl

theorem nonnegative (L : Rate Bool) (p : Bias) : 0 ≤ remaining p L := by
  exact (av_mean (out p L)).pos entropy_ct fun q _ =>
    neg_nonneg.mpr (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (q.nn i) (Real.log_nonpos (q.nn i) (q.le i)))

def residual (j : ℕ) (x y : Belief) :=
  av y fun p => remaining p (send j x)

theorem residual_series (j : ℕ) (x y : Belief) :
    HasSum (fun i => coeff i * (1-m₂ x i ^ j) * (1-m₂ y i)) (residual j x y) := by
  have he (p : Bias) : remaining p (send j x) =
      entropy p - checkCost j x + gain (send j x) p := by
    rw [(send_chan j x).site_entropy,send_known]
  unfold residual
  simp_rw [he]
  rw [av_add (f:=fun p => entropy p - checkCost j x) _ (entropy_ct.sub continuous_const) (send_chan _ _).gain_ct,
    av_sub _ entropy_ct continuous_const,av_const]
  refine (((entropy_series y).sub (cost_series j x)).add (kernel_series j x y)).congr_fun
    fun i => ?_
  ring

/-- The entropy inner product for two independent observations of the same bit. -/
def pairCost := residual 1

theorem pair_series (x y : Belief) :
    HasSum (fun i => coeff i * (1-m₂ x i)*(1-m₂ y i)) (pairCost x y) := by
  simp only [pairCost]
  simpa only [pow_one] using residual_series 1 x y

theorem pair_pos (x y : Belief) : 0 ≤ pairCost x y :=
  hasSum_le (fun i => mul_nonneg
    (mul_nonneg (coeff_pos i).le (sub_nonneg.mpr (moment_range x i).2))
    (sub_nonneg.mpr (moment_range y i).2)) hasSum_zero (pair_series x y)

theorem pair_comm (x y : Belief) : pairCost x y = pairCost y x :=
  (pair_series x y).unique ((pair_series y x).congr_fun fun _ => by ring)

theorem pair_le (h : ∀ i, m₂ x i ≤ m₂ y i) : pairCost y y ≤ pairCost x x :=
  hasSum_le (fun i =>
    have hz := sub_nonneg.mpr (moment_range y i).2
    have hu := sub_le_sub_left (h i) 1
    mul_le_mul (mul_le_mul_of_nonneg_left hu (coeff_pos i).le) hu hz
      (mul_nonneg (coeff_pos i).le (sub_nonneg.mpr (moment_range x i).2)))
    (pair_series y y) (pair_series x x)

theorem pair_line (x y z : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pairCost z (chord fair x y t) = (1-t)*pairCost z x + t*pairCost z y :=
  chord_eval fair _ _ ht ((av_ct entropy_ct).comp (send_chan 1 z).out_ct)

theorem pair_square (x y : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let z := chord fair x y t
    pairCost z z =
      (1-t)^2*pairCost x x + 2*t*(1-t)*pairCost x y + t^2*pairCost y y := by
  dsimp only
  rw [pair_line _ _ _ ht,pair_comm _ x,pair_comm (chord fair x y t) y,
    pair_line _ _ _ ht,pair_line _ _ _ ht,pair_comm y x]
  ring
end Stability
end Codes.Density
