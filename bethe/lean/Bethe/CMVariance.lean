module
public import Bethe.Moments

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem unit_int {f : X → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ :=
  int_bound hf (L:=1) fun x => (abs_of_nonneg (h x).1).trans_le (h x).2

theorem unit_sq {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : x^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by nlinarith [h.1,h.2]⟩

theorem unit_diff {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (x-y)^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by nlinarith [show -1 ≤ x-y by linarith [hx.1,hy.2],
    show x-y ≤ 1 by linarith [hx.2,hy.1]]⟩

theorem square_mean {f : X → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    (∫ x, (f x-a)^2 ∂μ) = (∫ x, f x^2 ∂μ) - (∫ x, f x ∂μ) * (2*a) + a^2 := by
  have hi := unit_int (μ:=μ) hf h
  have hj := unit_int (μ:=μ) (hf.pow_const 2) (fun x => unit_sq (h x))
  simp_rw [show ∀ x, (f x-a)^2 = f x^2 - f x * (2*a) + a^2 from fun x => by ring]
  rw [integral_add (f:=fun x => f x^2-f x*(2*a)) (hj.sub (hi.mul_const _)) (integrable_const _),
    integral_sub hj (hi.mul_const _),integral_mul_const,integral_const,probReal_univ,one_smul]

namespace Empirical
variable {C : ℕ → Config} {W c : ℝ} {D : Data W} [D.Positive] (h : Empirical C D)
    (K : Fields D) (P : Paint) (r : ℕ)

include h

theorem variance (hc : 0 < c) (i : ℕ) :
    Tendsto (fun n => ∫ ω, ((C n).density hc P r i ω - atom D.limitTree P r i)^2 ∂(C n).law K)
      atTop (𝓝 0) := by
  let a := atom D.limitTree P r i
  have he := ((h.moments K P r hc i true).sub
    ((h.moments K P r hc i false).mul_const (2*a))).add_const (a^2)
  have heq : moment true a - moment false a * (2*a) + a^2 = 0 := by simp [moment];ring
  rw [heq] at he
  exact he.congr' (Eventually.of_forall fun n => (square_mean (μ:=(C n).law K)
    ((C n).density_meas hc P r i) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) a).symm)

end Empirical
end
end Bethe.CM
