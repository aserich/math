module
public import Cycles.Product
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Real
open scoped Classical ENNReal

namespace Labels

def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unitLaw := ⟨by
  rw [unitLaw,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_Icc]
  simp⟩

instance : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance

theorem unit_ae : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem cdf {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : unitLaw.real (Set.Iic x) = x := by
  have he : Set.Iic x ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 x := by
    ext y
    exact ⟨fun e => ⟨e.2.1,e.1⟩,fun e => ⟨e.2,e.1,e.2.trans h.2⟩⟩
  rw [Measure.real,unitLaw,Measure.restrict_apply measurableSet_Iic,he,volume_Icc,
    sub_zero,ENNReal.toReal_ofReal h.1]

variable {I J : Type} [Fintype I] [Fintype J]
def cube (I : Type) [Fintype I] : Measure (I → ℝ) := Measure.pi (fun _ => unitLaw)

instance : IsProbabilityMeasure (cube I) := by unfold cube; infer_instance

theorem subcube (e : J → I) (he : Function.Injective e) :
    MeasurePreserving (fun u : I → ℝ => u ∘ e) (cube I) (cube J) := by
  have hm : Measurable (fun u : I → ℝ => u ∘ e) :=
    Measurable.of_eval (fun j => measurable_pi_apply (e j))
  refine ⟨hm, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t := Function.extend e s (fun _ => Set.univ)
  have ht (j : J) : t (e j) = s j := he.extend_apply s _ _
  have hpre : (fun u : I → ℝ => u ∘ e) ⁻¹' Set.univ.pi s =
      (↑(Finset.univ.image e) : Set I).pi t := by
    ext u
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,
      Finset.mem_coe,Finset.mem_image,Function.comp_apply]
    constructor
    · rintro h _ ⟨j,_,rfl⟩
      rw [ht]
      exact h j
    intro h j
    rw [← ht j]
    exact h _ ⟨j,Finset.mem_univ _,rfl⟩
  rw [hpre,cube,Measure.pi_pi_finset,Finset.prod_image he.injOn]
  simp only [ht]

theorem all_in : ∀ᵐ u ∂cube I, ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : I => unitLaw) i).ae unit_ae

variable [DecidableEq I]
def refresh (i : I) (z : (I → ℝ) × ℝ) := Function.update z.1 i z.2

omit [Fintype I] in
theorem measurable_refresh (i : I) : Measurable (refresh i) := by
  apply Measurable.of_eval
  intro j
  by_cases e : j = i
  · simp only [refresh,e,Function.update_self]; exact measurable_snd
  · simp only [refresh,Function.update_of_ne e]
    exact (measurable_pi_apply j).comp measurable_fst

theorem refresh_preserves (i : I) :
    MeasurePreserving (refresh i) ((cube I).prod unitLaw) (cube I) := by
  refine ⟨measurable_refresh i,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  rw [Measure.map_apply (measurable_refresh i) (MeasurableSet.univ_pi hs)]
  have e : refresh i ⁻¹' Set.univ.pi s =
      ((↑(Finset.univ.erase i) : Set I).pi s) ×ˢ (s i) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod,
      Finset.mem_coe,Finset.mem_erase,Finset.mem_univ,and_true,refresh]
    constructor
    · intro h
      exact ⟨fun j hj => by simpa only [Function.update_of_ne hj] using h j,
        by simpa only [Function.update_self] using h i⟩
    intro h j
    by_cases hj : j = i
    · rw [hj,Function.update_self]; exact h.2
    rw [Function.update_of_ne hj]
    exact h.1 j hj
  rw [e,Measure.prod_prod,cube,Measure.pi_pi_finset,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem integrate_refresh (i : I) (f : (I → ℝ) → ℝ) (hf : Integrable f (cube I)) :
    ∫ u, (∫ t, f (Function.update u i t) ∂unitLaw) ∂cube I = ∫ u, f u ∂cube I := by
  have h := refresh_preserves i
  have hi := h.integrable_comp_of_integrable hf
  refine (integral_prod _ hi).symm.trans ?_
  have hm := hf.aestronglyMeasurable
  rw [← h.map_eq] at hm
  exact (integral_map h.measurable.aemeasurable hm).symm.trans (by rw [h.map_eq])

theorem distinct : ∀ᵐ t ∂cube I, Function.Injective t := by
  suffices ∀ᵐ t ∂cube I, ∀ i j, i ≠ j → t i ≠ t j from
    this.mono fun _ h _ _ he => Classical.byContradiction fun hne => h _ _ hne he
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · simp [hij]
  have h := refresh_preserves i
  suffices ∀ᵐ t ∂cube I, t i ≠ t j from this.mono fun _ e _ => e
  have hs : MeasurableSet {t : I → ℝ | t i ≠ t j} :=
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  rw [← h.map_eq,ae_map_iff h.measurable.aemeasurable hs]
  refine (Measure.ae_prod_iff_ae_ae (h.measurable hs)).mpr ?_
  apply Eventually.of_forall
  intro t
  change ∀ᵐ x ∂unitLaw, Function.update t i x i ≠ Function.update t i x j
  simp only [Function.update_self,Function.update_of_ne (Ne.symm hij)]
  exact unitLaw.ae_ne _
end Labels
end
end Cycles
