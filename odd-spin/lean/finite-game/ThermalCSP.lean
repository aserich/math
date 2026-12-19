import Objective

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace CSP

open Counts Bulk Fusion

variable {κ : Type} {p n : ℕ}

variable [Fintype κ] [Nonempty κ]

def extensive (F : Table κ p) (d : ℝ≥0) (N : ℕ) :=
  randomLength (d*N) (Counts.bondLaw N p) (opt F)

lemma thermal_bound {N : ℕ} {F : Table κ p} (h : Admissible F) (d : ℝ≥0) {β : ℝ} (hβ : 0 < β) (hn : 0 < N) :
    poissonGraph d (signed (scaled β F)) N / N / β ≤ extensive F d N / N ∧
    extensive F d N / N ≤ poissonGraph d (signed (scaled β F)) N / N / β + Real.log 2 / β := by
  let P := Counts.bondLaw (κ := Labels κ p) N p
  let μ := poissonMeasure (d*N)
  let u := fun n => sampling P n (pressureList (signed (scaled β F)))
  let v := fun n => β*sampling P n (opt F)
  have hc : ∀ e s, |signed (scaled β F) e s| ≤ β := by
    intro e s
    change |β*signed F e s| ≤ β
    rw [abs_mul,abs_of_pos hβ]
    exact mul_le_of_le_one_right hβ.le (h _ _)
  have hi : Integrable u μ :=
    (pressure_regular _ _ hβ.le hc).integrable _ _
  have hj : Integrable v μ :=
    ((opt_regular N h).integrable _ _).const_mul β
  have h₁ : ∫ n, u n ∂μ ≤ ∫ n, v n ∂μ := by
    refine integral_mono hi hj fun n => ?_
    unfold u v
    rw [← samp_mul]
    exact Ground.sample_mono _ _ fun xs => (squeeze F hβ xs hn).2
  have h₂ : (∫ n, v n - N*Real.log 2 ∂μ) ≤ ∫ n, u n ∂μ := by
    refine integral_mono (hj.sub (integrable_const _)) hi fun n => ?_
    unfold u v
    rw [← samp_mul,← samp_const P n (N*Real.log 2),← samp_sub]
    exact Ground.sample_mono _ _ fun xs => (squeeze F hβ xs hn).1
  rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul] at h₂
  unfold v at h₁ h₂
  rw [integral_const_mul] at h₁ h₂
  change poissonGraph d (signed (scaled β F)) N ≤ β*extensive F d N at h₁
  change β*extensive F d N - N*Real.log 2 ≤ poissonGraph d (signed (scaled β F)) N at h₂
  have hN : (0:ℝ) < N := by positivity
  constructor <;> field_simp <;> linarith

end CSP


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
