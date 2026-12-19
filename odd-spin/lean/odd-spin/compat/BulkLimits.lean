-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LocalBudget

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

variable {p L N : ℕ} [NeZero N] {B : ℝ} {F : Table κ p}
    {I : ℕ → Type} [∀ k,Fintype (I k)] [∀ k,DecidableEq (I k)]

def weighted (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r s t : ℝ≥0)
    (Q : Tests κ I L) :=
  ∫ z, averageGain (decorate u z) F r s Q ∂points L N t

def cavity (N : ℕ) [NeZero N] (d : ℝ≥0) (F : Table κ p) (u : Kind L → ℝ) (Q : Tests κ I L) :=
  weighted N F u (reservoirRate d p N) (intensity p d) (scoreRate N) Q

def patch (N : ℕ) [NeZero N] (d : ℝ≥0) (F : Table κ p) (u : Kind L → ℝ) :=
  weighted N F u (reservoirRate d p N) (excessRate p d) (scoreRate N) (batch F L)

def jointError (B : ℝ) (d : ℝ≥0) (p N : ℕ) := drift N + (newError B d p N + oldError B d p N)
def exchangeError (B : ℝ) (d : ℝ≥0) (p N : ℕ) :=
  2 * (scoreScale N / N) + 2 * newError B d p N

lemma joint_limit (B : ℝ) (d : ℝ≥0) (p : ℕ) : Tendsto (jointError B d p) atTop (𝓝 0) := by
  have hh := (scoreScale_succ_difference_tendsto.add (scoreScale_div_succ_tendsto.const_mul 2)).add
    ((newError_limit B d p).add (oldError_limit B d p))
  simp only [mul_zero,add_zero] at hh
  exact hh

lemma sublinear : Tendsto (fun n : ℕ => scoreScale n / n) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [SizeCoupling.scoreScale_div hn,neg_div]; rfl

lemma exchange_limit (B : ℝ) (d : ℝ≥0) (p : ℕ) :
    Tendsto (exchangeError B d p) atTop (𝓝 0) := by
  have hh := (sublinear.const_mul 2).add ((newError_limit B d p).const_mul 2)
  simp only [mul_zero,add_zero] at hh
  exact hh

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
