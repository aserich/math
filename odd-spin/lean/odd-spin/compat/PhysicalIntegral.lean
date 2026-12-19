-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PhysicalScatter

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

variable {p L N : ℕ}

lemma joint_meas {A : Type} [MeasurableSpace A] (g : A → Points L N → ℝ)
    (h : ∀ t, Measurable (fun a => g a t)) :
    Measurable (fun z : A × Points L N => g z.1 z.2) :=
  measurable_prodSigma (f := fun a k b => g a ⟨k,b⟩)
    (fun k => measurable_from_prod_countable_left (fun b => h ⟨k,b⟩))

lemma physical_integral (F : Table κ p) (r : ℕ → ℝ≥0)
    (g : Points L (max N 1) → Energy (max N 1) → ℝ)
    (hm : ∀ z, Measurable (g z)) {B : ℝ} (hb : ∀ z E, |g z E| ≤ B + |bareLog E| + z.1) :
    (∫ z, g z.2.2 (realized (clause F) z.2.1) ∂P (make F r) L N) =
      ∫ t, ∫ E, g t E ∂distribution (max N 1) F (r N) ∂points L (max N 1) (scoreRate N) := by
  let ξ := rootLaw N (fun _ => Measure.dirac (0:ℝ))
  let μ := compoundRootLaw ((Counts.bondLaw (κ := κ) N p).asProbability storeMark).toMeasure (r N)
  let ν := points L (max N 1) (scoreRate N)
  let V := realized (clause (N := max N 1) F)
  let h := fun z : Sigma (RootPath ℝ) × Points L (max N 1) => g z.2 (V z.1)
  have he : μ.map V = distribution (max N 1) F (r N) :=
    realized_law _ _ _
  have hx : Measurable V := realized_meas _
  have hi : Integrable (fun z => bareLog (V z)) μ := by
    have hh := integrable_lipschitz_of_id _ (dist_first (max N 1) F (r N)) (bare_lip _)
    rw [← he,integrable_map_measure (bare_lip _).continuous.aestronglyMeasurable hx.aemeasurable] at hh
    exact hh
  have ha : Integrable h (μ.prod ν) := by
    have hh : Measurable h := joint_meas (fun a t => g t (V a)) (fun t => (hm t).comp hx)
    apply (((integrable_const B).add (hi.abs.comp_fst ν)).add
      ((census _ _ _).1.comp_snd μ)).mono' hh.aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb _ _
  change (∫ z, h z.2 ∂ξ.prod (μ.prod ν)) = _
  rw [integral_fun_snd h,probReal_univ,one_smul,integral_prod_symm _ ha]
  apply integral_congr_ae; apply ae_of_all; intro z
  exact ((integral_map hx.aemeasurable (hm z).aestronglyMeasurable).symm).trans
    (congrArg (fun m => ∫ y, g z y ∂m) he)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
