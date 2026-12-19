import Thermal

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

lemma sample_mono {α : Type} [Fintype α] (P : FiniteLaw α) (k : ℕ) {G H : List α → ℝ}
    (h : ∀ xs, G xs ≤ H xs) : sampling P k G ≤ sampling P k H := by
  rw [sampling_pi,sampling_pi]
  exact FiniteLaw.expect_mono _ fun _ => h _

def extensive (p : ℕ) (d : ℝ≥0) (N : ℕ) :=
  randomLength (d*N) (bondLaw N p) best

lemma thermal_bound {N p : ℕ} (d : ℝ≥0) {β : ℝ} (hβ : 0 < β) (hn : 0 < N) :
    poissonGraph d (signedTable p β) N / N / β ≤ extensive p d N / N ∧
    extensive p d N / N ≤ poissonGraph d (signedTable p β) N / N / β + Real.log 2 / β := by
  let P := bondLaw (κ := Spin) N p
  let μ := poissonMeasure (d*N)
  let u := fun n => sampling P n (pressureList (signedTable p β))
  let v := fun n => β*sampling P n best
  have hi : Integrable u μ :=
    (pressure_regular _ _ hβ.le (cost_bound hβ)).integrable _ _
  have hj : Integrable v μ :=
    ((best_regular _ _).integrable _ _).const_mul β
  have h₁ : ∫ n, u n ∂μ ≤ ∫ n, v n ∂μ := by
    refine integral_mono hi hj fun n => ?_
    unfold u v
    rw [← samp_mul]
    exact sample_mono _ _ fun xs => (squeeze hβ xs hn).2
  have h₂ : (∫ n, v n - N*Real.log 2 ∂μ) ≤ ∫ n, u n ∂μ := by
    refine integral_mono (hj.sub (integrable_const _)) hi fun n => ?_
    unfold u v
    rw [← samp_mul,← samp_const P n (N*Real.log 2),← samp_sub]
    exact sample_mono _ _ fun xs => (squeeze hβ xs hn).1
  rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul] at h₂
  unfold v at h₁ h₂
  rw [integral_const_mul] at h₁ h₂
  change poissonGraph d (signedTable p β) N ≤ β*extensive p d N at h₁
  change β*extensive p d N - N*Real.log 2 ≤ poissonGraph d (signedTable p β) N at h₂
  have hN : (0:ℝ) < N := by positivity
  constructor <;> field_simp <;> linarith

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
