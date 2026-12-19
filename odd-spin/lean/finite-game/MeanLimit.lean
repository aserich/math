import Distance

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {d : ℝ≥0} {z : ℝ}

/-- The expectation of the *absolute* deviation of the intensive
quantity. A fixed count uses floor(d n). -/
def error {α : Type} [Fintype α] (fixed : Bool) (d : ℝ≥0) (n : ℕ) (P : FiniteLaw α)
    (G : List α → ℝ) (z : ℝ) : ℝ :=
  (if fixed then sampling P ⌊(d:ℝ)*n⌋₊ (distance G (n*z))
   else randomLength (d*n) P (distance G (n*z))) / n

lemma error_ge {α : Type} [Fintype α] (u : Bool) (d : ℝ≥0) (n : ℕ) (P : FiniteLaw α)
    (G : List α → ℝ) (z : ℝ) : 0 ≤ error u d n P G z := by
  refine div_nonneg ?_ (by positivity)
  split
  · exact sample_nonneg _ _ _ _
  · exact integral_nonneg (fun _ => sample_nonneg _ _ _ _)

lemma errors {α : ℕ → Type} [∀ n, Fintype (α n)] (P : ∀ n, FiniteLaw (α n))
    (G : ∀ n, List (α n) → ℝ) (h : ∀ n, Regular (G n) 1) (u : Bool)
    (hv : Tendsto (fun n : ℕ => randomLength (d*n) (P n) (G n)/n) atTop (𝓝 z)) :
    Tendsto (fun n => error u d n (P n) (G n) z) atTop (𝓝 0) := by
  have ht := (((poisson_vanish d).const_mul 3).add
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))).add
    (hv.sub_const z).abs
  rw [mul_zero,add_zero,sub_self,abs_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun n => error_ge _ _ _ _ _ _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : (0:ℝ) < n := by positivity
  have he : |randomLength (d*n) (P n) (G n)/n-z| =
      |randomLength (d*n) (P n) (G n)-n*z|/n := by
    have hh : randomLength (d*n) (P n) (G n)/n-z =
        (randomLength (d*n) (P n) (G n)-n*z)/n := by field_simp
    rw [hh,abs_div,abs_of_pos hN]
  simp only [he,← mul_div_assoc,← add_div,error]
  apply div_le_div_of_nonneg_right _ hN.le
  split
  · have hh := fixed_dist (d*n) (P n) (h n) ((n:ℝ)*z)
    rw [NNReal.coe_mul,NNReal.coe_natCast] at hh
    exact hh.trans (by linarith [Real.sqrt_nonneg ((d:ℝ)*n)])
  · simpa only [NNReal.coe_mul,NNReal.coe_natCast] using
      poisson_dist (d*n) (P n) (h n) ((n:ℝ)*z)

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
