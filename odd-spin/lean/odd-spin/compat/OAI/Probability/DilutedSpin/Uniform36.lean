-- Compatibility support for the Lean 4.36.0 port of OpenAI Family 221.
module
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
@[expose] public section
open scoped ENNReal
namespace PMF
noncomputable def equalMass (ι : Type*) [Fintype ι] [Nonempty ι] : PMF ι :=
  PMF.ofFintype (fun _ => (Fintype.card ι : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])
@[simp] theorem equalMass_apply {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    equalMass ι i = (Fintype.card ι : ℝ≥0∞)⁻¹ := rfl
end PMF
