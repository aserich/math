-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import CompoundTest

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p N : ℕ} {F : Table κ p} {B : ℝ}

def newError (B : ℝ) (d : ℝ≥0) (p N : ℕ) :=
  B*cavityBadRate d p N + |(oneNewRate d p N:ℝ) - (intensity p d:ℝ)| * B

def oldError (B : ℝ) (d : ℝ≥0) (p N : ℕ) :=
  |(d:ℝ)*N - (reservoirRate d p N:ℝ) - (excessRate p d:ℝ)| * B

lemma newError_limit (B : ℝ) (d : ℝ≥0) (p : ℕ) :
    Tendsto (newError B d p) atTop (𝓝 0) := by
  have hh : (intensity p d:ℝ) = (d:ℝ)*(p+1) := by
    rw [intensity,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,mul_comm]
  have h := ((cavityBadRate_tendsto d p).const_mul B).add
    (((oneNewRate_tendsto d p).sub_const (intensity p d:ℝ)).abs.mul_const B)
  rw [← hh,sub_self,abs_zero,zero_mul,mul_zero,zero_add] at h
  exact h

lemma oldError_limit (B : ℝ) (d : ℝ≥0) (p : ℕ) :
    Tendsto (oldError B d p) atTop (𝓝 0) := by
  have hh : (excessRate p d:ℝ) = (d:ℝ)*p := by
    rw [excessRate,NNReal.coe_mul,NNReal.coe_natCast,mul_comm]
  have h := (((reservoir_deficit_tendsto d p).sub_const (excessRate p d:ℝ)).abs.mul_const B)
  rw [← hh,sub_self,abs_zero,zero_mul] at h
  exact h

lemma shift_lip {f : Energy N → ℝ} (h : LipschitzWith 1 f) (x : Energy N) :
    LipschitzWith 1 (fun y => f (x+y)) := by
  simpa only [mul_one,Function.comp_def] using h.comp (isometry_add_left x).lipschitzWith

lemma rate_change {A : Type} [Fintype A] [Nonempty A] {V : A → Energy N}
    (P : FiniteLaw A) (hv : ∀ a, ‖V a‖ ≤ B) (r s : ℝ≥0)
    {f : Energy N → ℝ} (h : LipschitzWith 1 f) :
    |(∫ E, f E ∂compoundPoisson r (P.asProbability V).toMeasure) -
      (∫ E, f E ∂compoundPoisson s (P.asProbability V).toMeasure)| ≤ |(r:ℝ)-s| * B := by
  have hh := compoundPoisson_rate_bound r s _ (finite_first V P) h
  rw [FiniteLaw.integral_asProbability,NNReal.coe_one,one_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact (P.expect_mono (g := fun _ => B) hv).trans_eq (P.expect_const _)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
