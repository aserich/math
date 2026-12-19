-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import EnergyLaw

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

variable {p N : ℕ}

def Symmetric (F : Table κ p) := ∀ j k,
  ∃ π : Equiv.Perm κ, ∀ e s x, F e (join j s x) = F (π e) (join k s x)

lemma signed_symmetric (p : ℕ) (β : ℝ) : Symmetric (signedTable p β) := by
  intro j k
  refine ⟨Equiv.refl _,?_⟩
  intro e s x
  rw [signed_join,signed_join]; rfl

omit [Fintype κ] [Nonempty κ] in
lemma clause_bound {B : ℝ} {F : Table κ p} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (a : Mark κ N (p+1)) :
    ‖clause F a‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hb).mpr (fun _ => by rw [Real.norm_eq_abs]; exact hf _ _)

omit [Fintype κ] [Nonempty κ] in
lemma arrival_bound {B : ℝ} {F : Table κ p} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (j : Fin (p+1)) (a : Mark κ N p) :
    ‖arriving F j a‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hb).mpr (fun _ => by rw [Real.norm_eq_abs]; exact hf _ _)

variable [MeasurableSpace κ] [MeasurableSingletonClass κ]

theorem uniform_move (π : Equiv.Perm κ) : IdentDistrib π id (finiteUniform κ) (finiteUniform κ) := by
  refine ⟨(measurable_of_countable _).aemeasurable,measurable_id.aemeasurable,?_⟩
  rw [Measure.map_id]
  apply Measure.ext_of_singleton; intro a
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a),
    show π ⁻¹' {a} = {π.symm a} by ext; simp [Equiv.eq_symm_apply],
    finiteUniform,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.equalMass_apply,
    PMF.equalMass_apply]

variable [NeZero N]
lemma clause_mapped (N : ℕ) [NeZero N] (F : Table κ p) :
    Measure.map (clause F) ((finiteUniform κ).prod (finiteUniform (Fin (p+1) → Fin N))) =
      (clauseLaw N F).toMeasure := pair_formula _

lemma old_mapped (N : ℕ) [NeZero N] (F : Table κ p) (r : ℝ≥0) :
    compoundPoisson r (Measure.map (fun z : Mark κ N (p+1) =>
      clause F (z.1,fun i => (z.2 i).succ))
      ((finiteUniform κ).prod (finiteUniform (Fin (p+1) → Fin N)))) =
    Measure.map liftOldEnergy (distribution N F r) := by
  rw [distribution,compoundPoisson_map_linear,← clause_mapped,
    Measure.map_map (liftOldEnergy (N := N)).measurable (measurable_of_countable _)]
  rfl

lemma new_mapped (N : ℕ) [NeZero N] {F : Table κ p} (hs : Symmetric F) (j : Fin (p+1)) :
    Measure.map (fun z : κ × Fin (p+1) × (Fin p → Fin N) =>
      clause F (z.1,z.2.1.insertNth (α := fun _ => Fin (N+1)) 0 (fun i => (z.2.2 i).succ)))
      ((finiteUniform κ).prod (finiteUniform (Fin (p+1) × (Fin p → Fin N)))) =
    (arrivalLaw N F j).toMeasure := by
  unfold arrivalLaw
  rw [← pair_formula]
  apply map_redundant_finite_mark _ _ _ (measurable_of_countable _) (measurable_of_countable _)
  intro k y
  obtain ⟨π,hπ⟩ := hs k j
  have he (e) : clause F (e,k.insertNth (α := fun _ => Fin (N+1)) 0 (fun i => (y i).succ)) =
      arriving F j (π e,y) := by
    funext σ
    unfold clause
    dsimp only [Function.comp_def]
    rw [spin_insertNth]
    exact hπ _ _ _
  simp only [he]
  exact (uniform_move π).comp (u := fun x => arriving F j (x,y)) (measurable_of_countable _)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
