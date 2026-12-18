module
public import Bethe.GWThreshold
public import Bethe.GWMaximum
public import Bethe.ExcessBoundary

@[expose] public section
namespace Bethe.GW.Data
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W c w : ℝ} (D : Data W) (hw : 0 ≤ w)

def clear (s : Site W) : Site w := (s.1,⟨0,le_rfl,hw⟩)
def clearTip (t : Tip W) : Tip w := (t.1,⟨0,le_rfl,hw⟩)
def change (z : Bond W) : Bond w := (⟨w,hw,le_rfl⟩,z.2)

theorem clear_m : Measurable (clear (W:=W) hw) := measurable_fst.prodMk measurable_const
theorem clearTip_m : Measurable (clearTip (W:=W) hw) := measurable_fst.prodMk measurable_const

/-- Only the degree law of D is retained. -/
def activity : Data w where
  cap := hw
  sites := D.sites.map (clear hw)
  weights := Measure.dirac ⟨w,hw,le_rfl⟩
  siteProb := (Measure.isProbabilityMeasure_map_iff (clear_m hw).aemeasurable).mpr inferInstance
  finite := (integrable_map_measure (meas_discrete (fun n : ℕ => (n:ℝ))
    measurable_fst).aestronglyMeasurable (clear_m hw).aemeasurable).mpr D.finite

theorem clear_law : MeasurePreserving (clear hw) D.sites (D.activity hw).sites :=
  ⟨clear_m _,rfl⟩

theorem mean_activity : (D.activity hw).mean = D.mean :=
  (expectation (D.clear_law hw) (meas_discrete (fun n : ℕ => (n:ℝ)) measurable_fst)).symm

theorem zero_site : ∀ᵐ s ∂(D.activity hw).sites, s.2.val = 0 := by
  rw [← (D.clear_law hw).map_eq]
  exact ae_map_iff (clear_m hw).aemeasurable
    (measurableSet_eq_fun measurable_snd.subtype_val measurable_const) |>.mpr
      (Eventually.of_forall fun _ => rfl)

theorem one_weight : ∀ᵐ e ∂(D.activity hw).weights, e.val = w :=
  by
    change ∀ᵐ e ∂Measure.dirac (⟨w,hw,le_rfl⟩ : Mark w), e.val = w
    rw [ae_dirac_iff (measurableSet_eq_fun measurable_subtype_coe measurable_const)]

theorem change_law : MeasurePreserving (change hw) D.bonds (D.activity hw).bonds := by
  have he : MeasurePreserving (fun _ => (⟨w,hw,le_rfl⟩ : Mark w)) D.weights
      (D.activity hw).weights := by
    refine ⟨measurable_const,?_⟩
    rw [Measure.map_const,measure_univ,one_smul];rfl
  exact he.prod (MeasurePreserving.id Labels.unitLaw)

theorem mass_activity : D.mass.map (clearTip hw) = (D.activity hw).mass := by
  unfold mass
  rw [Measure.map_sum (clearTip_m hw).aemeasurable]
  congr 1
  funext i
  rw [Measure.map_map (clearTip_m hw) (mpoint i),← (D.clear_law hw).map_eq,
    Measure.restrict_map (clear_m hw) (measurableSet_lt measurable_const measurable_fst),
    Measure.map_map (mpoint i) (clear_m hw)]
  rfl

theorem tip_law : MeasurePreserving (clearTip hw) D.palm (D.activity hw).palm := by
  refine ⟨clearTip_m _,?_⟩
  rw [palm,palm,Measure.map_smul _ (clearTip_m hw).aemeasurable,D.mean_activity,D.mass_activity]

instance positive_activity [D.Positive] : (D.activity hw).Positive :=
  ⟨(D.mean_activity hw).symm ▸ D.positive⟩

end
end Bethe.GW.Data
