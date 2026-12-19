-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Symmetry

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

variable {p N : ℕ} [NeZero N] {F : Table κ p} {B : ℝ}

def extend (N : ℕ) [NeZero N] (F : Table κ p) (j : Fin (p+1)) (r s : ℝ≥0)
    (f : Energy (N+1) → ℝ) :=
  ∫ E, ∫ G, f (liftOldEnergy E + G) ∂cloud N F j s ∂distribution N F r

lemma transfer_first (F : Table κ p) (r : ℝ≥0) :
    Integrable id (Measure.map (liftOldEnergy (N := N)) (distribution N F r)) := by
  rw [integrable_map_measure aestronglyMeasurable_id liftOldEnergy.measurable.aemeasurable]
  exact liftOldEnergy.integrable_comp (dist_first N F r)

lemma pair_integrable (F : Table κ p) (j : Fin (p+1)) (r s : ℝ≥0)
    {f : Energy (N+1) → ℝ} (hf : LipschitzWith 1 f) :
    Integrable (fun z : Energy N × Energy (N+1) => f (liftOldEnergy z.1 + z.2))
      ((distribution N F r).prod (cloud N F j s)) := by
  have hi := ((liftOldEnergy.integrable_comp (dist_first N F r)).comp_fst (cloud N F j s)).add
    ((cloud_first N F j s).comp_snd (distribution N F r))
  have hm : Measurable (fun z : Energy N × Energy (N+1) => f (liftOldEnergy z.1 + z.2)) :=
    hf.continuous.measurable.comp ((liftOldEnergy.measurable.comp measurable_fst).add measurable_snd)
  apply (hi.norm.add (integrable_const ‖f 0‖)).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  have hl := hf.norm_sub_le (liftOldEnergy z.1 + z.2) 0
  rw [sub_zero,NNReal.coe_one,one_mul] at hl
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hl le_rfl)

lemma extend_eq (F : Table κ p) (j : Fin (p+1)) (r s : ℝ≥0)
    {f : Energy (N+1) → ℝ} (hf : LipschitzWith 1 f) :
    (∫ x, f x ∂(Measure.map (liftOldEnergy (N := N)) (distribution N F r) ∗ cloud N F j s)) =
      extend N F j r s f := by
  rw [integral_conv (integrable_lipschitz_of_id _
    (integrable_id_conv _ _ (transfer_first F r) (cloud_first N F j s)) hf)]
  exact integral_map liftOldEnergy.measurable.aemeasurable
    (StronglyMeasurable.integral_prod_right' (f := fun z => f (z.1+z.2)) (by
      exact (hf.continuous.measurable.comp (measurable_fst.add measurable_snd)).stronglyMeasurable)).aestronglyMeasurable

lemma split_graph (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F)
    (j : Fin (p+1)) (d : ℝ≥0) {f : Energy (N+1) → ℝ} (h : LipschitzWith 1 f) :
    |(∫ E, f E ∂distribution (N+1) F (d*↑(N+1))) -
      extend N F j (reservoirRate d p N) (oneNewRate d p N) f| ≤ B*cavityBadRate d p N := by
  let : MeasurableSpace κ := ⊤
  let : MeasurableSingletonClass κ := ⟨fun _ => trivial⟩
  have hh := cavity_split_lipschitz_bound (finiteUniform κ) d p N (clause F)
    (measurable_of_countable _) hb (clause_bound hb hf) h
  rw [clause_mapped,old_mapped,new_mapped N hs j] at hh
  rw [← extend_eq F j _ _ h, Nat.cast_add,Nat.cast_one]
  exact hh

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
