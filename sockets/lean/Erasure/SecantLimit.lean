module
public import Erasure.Observed

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

theorem size_limit (he : ε ∈ Probability) :
    Tendsto (bySize bits36 checks he) atTop (𝓝 (maximum ε)) := by
  rw [funext (by_size bits36 checks he)]
  exact regular_limit he

def slope (x : ℝ) := response x ^ 3

theorem upper_slope (a b : ℝ) :
    maximum b - maximum a ≤ (b-a)*slope (best b) := by
  have ht : value a (best b) ≤ maximum a := best_max a (best_mem b)
  unfold maximum value slope at *
  linarith

theorem lower_slope (a b : ℝ) :
    (b-a)*slope (best a) ≤ maximum b - maximum a := by
  linarith [upper_slope b a]

theorem secant_left (ha : a ∈ Probability) (hb : b ∈ Probability) (hl : a < b)
    (hx : x*(b-a) < maximum b - maximum a) :
    ∀ᶠ n in atTop, x < marginal bits36 checks hb n := by
  filter_upwards [((size_limit hb).sub (size_limit ha)).eventually
    (Ioi_mem_nhds hx)] with n hn
  change x*(b-a) < bySize bits36 checks hb n - bySize bits36 checks ha n at hn
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hl.le)
  rw [mul_comm _ x]
  exact hn.trans_le (envelope bits36 checks ha hb hl.le n).2

theorem secant_right (ha : a ∈ Probability) (hb : b ∈ Probability) (hl : a < b)
    (hx : maximum b - maximum a < x*(b-a)) :
    ∀ᶠ n in atTop, marginal bits36 checks ha n < x := by
  filter_upwards [((size_limit hb).sub (size_limit ha)).eventually
    (Iio_mem_nhds hx)] with n hn
  change bySize bits36 checks hb n - bySize bits36 checks ha n < x*(b-a) at hn
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hl.le)
  rw [mul_comm _ x]
  exact lt_of_le_of_lt (envelope bits36 checks ha hb hl.le n).1 hn

theorem extrinsic_zero (he : ε ∈ Probability) (hl : ε < threshold) :
    Tendsto (marginal bits36 checks he) atTop (𝓝 0) := by
  have ht : threshold ∈ Probability :=
    ⟨by linarith [rate_bracket.1],by linarith [rate_bracket.2]⟩
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha => Eventually.of_forall fun _ => ha.trans_le (marginal_nonneg _ _ _ _)
  intro x hx
  apply secant_right he ht hl
  rw [below ht le_rfl,below he hl.le,sub_zero]
  exact mul_pos hx (sub_pos.mpr hl)


end
end OnePool.Erasure
