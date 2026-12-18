module
public import Erasure.Terms

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {ε : Fin d → ℝ} {μ : Belief}
variable [NeZero k]

/-- The expected site erasure probability less one unit for each
    check that would charge at least two erased inputs. -/
def scalar (v : Fin k → Fin d) (w : Fin k → Fin m) (ε : Fin d → ℝ) (x : ℝ) :=
  ((∑ i, atBit v w ε i x) - ∑ r, checkCost (count w r) x)/d

def bound (v : Fin k → Fin d) (w : Fin k → Fin m) (ε : Fin d → ℝ) (μ : Belief) :=
  ((∑ i, billBit v w ε μ i) + ∑ r, adjust μ (count w r))/d

theorem upper (v : Fin k → Fin d) (w : Fin k → Fin m)
    (he : ∀ i, ε i ∈ Probability) (μ : Belief) :
    Falls (corners μ) (scoreBits v w (transmit he) μ) (bound v w ε μ) := by
  constructor
  · exact div_le_div_of_nonneg_right
      (add_le_add_left (sum_le_sum (s := univ) (fun i _ => (site_test v w he μ i).1)) _) (by positivity)
  intro h
  unfold scoreBits bound count
  rw [sum_congr rfl (show ∀ i ∈ univ, site v w (transmit he) μ i = billBit v w ε μ i from
    fun i _ => (site_test v w he μ i).2 h)]

theorem convex_sum (v : Fin k → Fin d) (w : Fin k → Fin m)
    (ε : Fin d → ℝ) (μ : Belief) :
    HasSum (fun n => coeff n / log 2 * scalar v w ε (loss μ n)) (bound v w ε μ) := by
  have ha := hasSum_sum (s := univ)
    (f := fun i n => coeff n / log 2 * atBit v w ε i (loss μ n))
    (fun i _ => bit_series v w ε μ i)
  have hc := hasSum_sum (s := univ)
    (f := fun r n => coeff n / log 2 * (-checkCost (count w r) (loss μ n)))
    (fun r _ => cost_series μ (count w r))
  refine ((ha.add hc).div_const (d:ℝ)).congr_fun fun i => ?_
  simp only [← mul_sum,scalar,sum_neg_distrib]
  ring

theorem unit_sum : HasSum (fun n => coeff n / log 2) 1 := by
  simpa only [div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'] using amount_unit.div_const (log 2)

theorem scalar_max (v : Fin k → Fin d) (w : Fin k → Fin m)
    (he : ∀ i, ε i ∈ Probability) (μ : Belief)
    (ha : ∀ x ∈ Probability, scalar v w ε x ≤ a) : scoreBits v w (transmit he) μ ≤ a := by
  have ht := unit_sum.mul_right a
  rw [one_mul] at ht
  exact (upper v w he μ).1.trans (hasSum_le (fun n =>
    mul_le_mul_of_nonneg_left (ha _ ((loss_weight μ).unit n))
      (div_nonneg (coeff_pos n).le (log_nonneg (by norm_num)))) (convex_sum v w ε μ) ht)

theorem scalar_value (v : Fin k → Fin d) (w : Fin k → Fin m)
    (he : ∀ i, ε i ∈ Probability) (hx : x ∈ Probability) :
    scoreBits v w (transmit he) (eraseLaw hx) = scalar v w ε x := by
  rw [(upper v w he _).2 (erasure_corners hx)]
  have hs := unit_sum.mul_right (scalar v w ε x)
  rw [one_mul] at hs
  exact (convex_sum v w ε (eraseLaw hx)).unique
    (hs.congr_fun fun n => by rw [erasure_loss])


end
end OnePool.Erasure
