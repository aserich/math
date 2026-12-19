-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FiniteImage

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

variable {A : Type} [Fintype A] [Nonempty A] {N : ℕ}

def realized (V : A → Energy N) (t : Sigma (RootPath ℝ)) : Energy N :=
  ∑ i, V (labels t.1 t.2 i)

lemma realized_meas (V : A → Energy N) : Measurable (realized V) := by
  apply measurable_sigmaUncurry (f := fun n x => ∑ i, V (labels n x i))
  intro n
  exact Measurable.of_eval fun σ => by
    simp only [Finset.sum_apply]
    exact measurable_labels (fun z : Fin n → A => ∑ i, V (z i) σ)

lemma realized_law (V : A → Energy N) (P : FiniteLaw A) (r : ℝ≥0) :
    Measure.map (realized V) (compoundRootLaw (P.asProbability storeMark).toMeasure r) =
      compoundPoisson r (P.asProbability V).toMeasure := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  rw [← push_labels P V]
  exact map_compoundRoot_energy _ _ ((measurable_of_countable V).comp measurable_get) _

lemma finite_first (V : A → Energy N) (P : FiniteLaw A) :
    Integrable id (P.asProbability V).toMeasure := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let K := ∑ a, ‖V a‖
  have hm : Measurable (fun x => V (getMark x)) := (measurable_of_countable V).comp measurable_get
  rw [← push_labels P V,integrable_map_measure aestronglyMeasurable_id hm.aemeasurable]
  refine Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ ?_)
  intro x
  exact Finset.single_le_sum (fun a _ => norm_nonneg (V a)) (Finset.mem_univ _)

lemma finite_poisson (V : A → Energy N) (P : FiniteLaw A) (r : ℝ≥0)
    (f : Energy N → ℝ) (hf : LipschitzWith 1 f) :
    (∫ E, f E ∂compoundPoisson r (P.asProbability V).toMeasure) =
      ∫ k, (FiniteLaw.pi (fun _ : Fin k => P)).expect
        (fun z => f (∑ i, V (z i))) ∂poissonMeasure r := by
  have hi := integrable_lipschitz_of_id _ (compoundPoisson_integrable_id r _ (finite_first V P)) hf
  have hg := hf.continuous.measurable.aestronglyMeasurable (μ :=
    Measure.map (realized V) (compoundRootLaw (P.asProbability storeMark).toMeasure r))
  rw [← realized_law,integrable_map_measure hg (realized_meas V).aemeasurable] at hi
  rw [← realized_law,integral_map (realized_meas V).aemeasurable hg]
  let g := fun k x => f (∑ i,V (labels k x i))
  refine Eq.trans (integral_familyLaw _ _ g
    (fun k => measurable_labels (fun z => f (∑ i,V (z i)))) hi) ?_
  exact integral_congr_ae (ae_of_all _ fun k => unpack P (fun z => f (∑ i,V (z i))))

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
