module
public import Bethe.ProductVariance
public import Bethe.OriginalBounds
public import Bethe.SampleLimit

@[expose] public section
namespace Bethe.CM.Average
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

theorem squared_abs {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {g : A → ℝ} (hi : Integrable g ν) (hj : Integrable (fun x => (g x)^2) ν) :
    (∫ x, |g x| ∂ν)^2 ≤ ∫ x, (g x)^2 ∂ν := by
  let t := ∫ x, |g x| ∂ν
  have he : 0 ≤ ∫ x, (g x)^2 + t^2 - |g x| * (2*t) ∂ν :=
    integral_nonneg fun x => by
      change 0 ≤ (g x)^2 + t^2 - |g x| * (2*t)
      nlinarith [sq_nonneg (|g x|-t),sq_abs (g x)]
  rw [integral_sub (f:=fun x => (g x)^2 + t^2) (hj.add (integrable_const _)) (hi.abs.mul_const _),
      integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul,integral_mul_const] at he
  change 0 ≤ (∫ x, (g x)^2 ∂ν) + t^2 - t * (2*t) at he
  change t^2 ≤ _
  linarith

variable {I X : Type} [Fintype I] [Nonempty I] [MeasurableSpace X] (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (f : I → X → ℝ) {L : ℝ}
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ L)
    (hz : ∀ i, (∫ x, f i x ∂μ i) = 0)

include hm hb hz in
theorem error_bound :
    (∫ z, |centered f z| ∂Measure.infinitePi μ)^2 ≤ L^2 / (Fintype.card I:ℝ) :=
  (squared_abs (centered_int μ f hm hb) (square_int μ f hm hb)).trans (variance μ f hm hb hz)

end
end Bethe.CM.Average
