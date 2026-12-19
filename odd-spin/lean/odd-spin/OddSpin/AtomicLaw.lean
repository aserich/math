module
public import OddSpin.RefCheck

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Finite mixtures with arbitrary weights -/
open scoped ENNReal
open Set
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {p : ι → ℝ}

def draw (p : ι → ℝ) (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (s : ι → X) :
    ProbabilityMeasure X :=
  ⟨∑ i, ENNReal.ofReal (p i) • Measure.dirac (s i),⟨by
    simp only [sum_apply,smul_apply,smul_eq_mul,
      measure_univ,mul_one,←ENNReal.ofReal_sum_of_nonneg (fun i _ => h i),
      hp,ENNReal.ofReal_one]⟩⟩

lemma draw_int [MeasurableSingletonClass X] (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (s : ι → X) (f : X → ℝ) :
    (∫ x, f x ∂(draw p h hp s).toMeasure) = ∑ i, p i * f (s i) := by
  unfold draw; dsimp
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,ENNReal.toReal_ofReal (h _)]


end
end OddSpin.Layer
