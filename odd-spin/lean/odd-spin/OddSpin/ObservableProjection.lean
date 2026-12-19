module
public import OddSpin.RefCheck
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Projecting observables onto a smaller list of split times
The integrals agree against every bounded observable of the list.
In particular both sides of each pointwise error bound survive.
-/
variable {X Y : Type} [mx : MeasurableSpace X] [my : MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
  {π : X → Y} {u : X → ℝ} {v : Y → ℝ}

def Observed (π : X → Y) (μ : Measure X) (u : X → ℝ) (v : Y → ℝ) :=
  Measurable v ∧ μ[u|my.comap π] = v ∘ π

lemma observe (π : X → Y) (μ : Measure X) (u : X → ℝ) :
    ∃ v, Observed π μ u v := by
  obtain ⟨v,hv,he⟩ :=
    (stronglyMeasurable_condExp (μ:=μ) (f:=u) (m:=my.comap π)).exists_eq_measurable_comp
  exact ⟨v,hv.measurable,he⟩

omit [IsProbabilityMeasure μ] in
lemma proj_ae (hp : MeasurePreserving π μ ν) {P : Y → Prop}
    (hm : MeasurableSet {w | P w}) :
    (∀ᵐ w ∂ν, P w) ↔ ∀ᵐ t ∂μ, P (π t) := by
  rw [←hp.map_eq]; exact ae_map_iff hp.measurable.aemeasurable hm

lemma Observed.range (hv : Observed π μ u v) (hp : MeasurePreserving π μ ν) (hu : Test u)
    {l r : Y → ℝ} (hl : Test l) (hr : Test r)
    (hb : ∀ᵐ x ∂μ, l (π x) ≤ u x ∧ u x ≤ r (π x)) :
    ∀ᵐ y ∂ν, l y ≤ v y ∧ v y ≤ r y := by
  apply (proj_ae hp ((measurableSet_le hl.meas hv.1).inter (measurableSet_le hv.1 hr.meas))).mpr
  have hp' := hp.measurable
  have he : @Measurable X Y (my.comap π) my π := measurable_iff_comap_le.mpr le_rfl
  have hi := (hl.comp hp').int μ
  have hj := (hr.comp hp').int μ
  have hm := condExp_mono (m:=my.comap π) hi (hu.int μ) (hb.mono fun _ h => h.1)
  have hn := condExp_mono (m:=my.comap π) (hu.int μ) hj (hb.mono fun _ h => h.2)
  rw [condExp_of_stronglyMeasurable (f:=fun x => l (π x)) hp'.comap_le (hl.meas.comp he).stronglyMeasurable hi,
    hv.2] at hm
  rw [condExp_of_stronglyMeasurable (f:=fun x => r (π x)) hp'.comap_le (hr.meas.comp he).stronglyMeasurable hj,
    hv.2] at hn
  exact hm.and hn

lemma Observed.bound (hv : Observed π μ u v) (hp : MeasurePreserving π μ ν)
    (hm : Measurable u) (hu : ∀ x, |u x| ≤ 1) : ∀ᵐ y ∂ν, |v y| ≤ 1 := by
  have h := hv.range hp ⟨hm,1,hu⟩ (l:=fun _ => -1) (r:=fun _ => 1)
    ⟨measurable_const,1,by simp⟩ ⟨measurable_const,1,by simp⟩
    (Eventually.of_forall fun x => abs_le.mp (hu x))
  exact h.mono fun _ hh => abs_le.mpr hh

lemma Observed.integrate (hv : Observed π μ u v) (hp : MeasurePreserving π μ ν)
    (hu : Test u) {w : Y → ℝ} (hw : Test w) :
    (∫ x, u x*w (π x) ∂μ) = ∫ y, v y*w y ∂ν := by
  have he : @Measurable X Y (my.comap π) my π := measurable_iff_comap_le.mpr le_rfl
  have hi := (hu.mul (hw.comp hp.measurable)).int μ
  have hi' := condExp_mul_of_stronglyMeasurable_right
    (hw.meas.comp he).stronglyMeasurable hi (hu.int μ)
  rw [hv.2] at hi'
  rw [←hp.map_eq,integral_map (f:=fun y => v y*w y) hp.measurable.aemeasurable (hv.1.mul hw.meas).aestronglyMeasurable]
  exact (integral_condExp (f:=u*(w ∘ π)) (μ:=μ) hp.measurable.comap_le).symm.trans
    (integral_congr_ae hi')


end
end OddSpin.Layer
