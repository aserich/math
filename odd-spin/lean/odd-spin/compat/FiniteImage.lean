-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LiftClause

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [MeasurableSpace C] [MeasurableSingletonClass C]

lemma integral_ext {S : Type} [MeasurableSpace S] {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : S → ℝ, Measurable f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  refine Measure.ext fun t ht => ?_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ t) (measure_ne_top ν t)).mp
  change μ.real t = ν.real t
  rw [← integral_indicator_one ht,← integral_indicator_one ht]
  exact h _ (measurable_const.indicator ht)

lemma push_labels (P : FiniteLaw A) (f : A → C) :
    Measure.map (fun x => f (getMark x)) (P.asProbability storeMark).toMeasure =
      (P.asProbability f).toMeasure := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hm : Measurable (fun x => f (getMark x)) := (measurable_of_countable f).comp measurable_get
  refine integral_ext fun g hg => ?_
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,FiniteLaw.integral_asProbability,
    FiniteLaw.integral_asProbability]
  simp only [get_store]

def pair : FiniteLaw (A × B) :=
  FiniteLaw.uniform.bind (fun _ => FiniteLaw.uniform)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

lemma uniform_formula (g : A → ℝ) :
    (∫ x, g x ∂finiteUniform A) = FiniteLaw.uniform.expect g := by
  rw [integral_finiteUniform,FiniteLaw.expect_uniform,smul_eq_mul,div_eq_inv_mul]

lemma pair_formula (f : A × B → C) :
    Measure.map f ((finiteUniform A).prod (finiteUniform B)) =
      (pair.asProbability f).toMeasure := by
  refine integral_ext fun g hg => ?_
  rw [integral_map (measurable_of_countable f).aemeasurable hg.aestronglyMeasurable,
    integral_prod _ Integrable.of_finite,FiniteLaw.integral_asProbability,pair,FiniteLaw.expect_bind]
  simp_rw [uniform_formula]

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
