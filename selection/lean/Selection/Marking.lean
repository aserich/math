module
public import Selection.Thinning
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Marking under arbitrary, possibly overlapping, reference intensities. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace Sparse.Process

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {f g w : X → ℝ} {a : ℝ}

theorem tilt_integral (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (g : X → ℝ) :
    (∫ x, g x ∂tiltMeasure μ w) = ∫ x, w x * g x ∂μ := by
  rw [tiltMeasure,integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)]

theorem retention_integral [IsFiniteMeasure ν] (h : μ ≤ ν) (hw : Measurable w)
    (g : X → ℝ) :
    (∫ x, retention μ ν x * g x ∂tiltMeasure ν w) = ∫ x, g x ∂tiltMeasure μ w := by
  have hr := retention_subunit μ ν
  exact (tilt_integral hr.meas (fun x => (hr.range x).1) g).symm.trans
    (congrArg (fun m => ∫ x, g x ∂m) (cancellation h hw))

def tagged (μ ν : Measure X) (f g : X → ℝ) (x : X) :=
  retention μ (μ+ν) x * f x + (1-retention μ (μ+ν) x) * g x

theorem tagged_range (μ ν : Measure X) (hf : Subunit f) (hg : Subunit g) :
    Subunit (tagged μ ν f g) := by
  have hr := retention_subunit μ (μ+ν)
  refine ⟨(hr.meas.mul hf.meas).add ((measurable_const.sub hr.meas).mul hg.meas),?_⟩
  intro x
  have hx := (hr.range x).1
  have hy := sub_nonneg.mpr (hr.range x).2
  exact ⟨add_nonneg (mul_nonneg hx (hf.range x).1) (mul_nonneg hy (hg.range x).1),
    (add_le_add (mul_le_of_le_one_right hx (hf.range x).2)
      (mul_le_of_le_one_right hy (hg.range x).2)).trans_eq (add_sub_cancel _ _)⟩

/-- At coincident intensities, split using the reference RN derivative.
The resulting generating functional factors exactly under each true label. -/
theorem tagging [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hw : Measurable w)
    (hμ : IsFiniteMeasure (tiltMeasure μ w)) (hν : IsFiniteMeasure (tiltMeasure ν w))
    (hf : Subunit f) (hg : Subunit g) :
    gen (tiltMeasure (μ+ν) w) (tagged μ ν f g) =
      gen (tiltMeasure μ w) f * gen (tiltMeasure ν w) g := by
  have he : tiltMeasure (μ+ν) w = tiltMeasure μ w + tiltMeasure ν w := by
    unfold tiltMeasure
    ext E hE
    rw [add_apply,withDensity_apply _ hE,withDensity_apply _ hE,withDensity_apply _ hE,
      Measure.restrict_add,lintegral_add_measure]
  have hi : IsFiniteMeasure (tiltMeasure (μ+ν) w) := he.symm ▸ inferInstance
  have hr := retention_subunit μ (μ+ν)
  have hr' : Subunit (fun x => 1-retention μ (μ+ν) x) :=
    ⟨measurable_const.sub hr.meas,fun x => ⟨sub_nonneg.mpr (hr.range x).2,
      sub_le_self _ (hr.range x).1⟩⟩
  have hm : μ ≤ μ + ν := Measure.le_add_right le_rfl
  rw [generation (tagged_range μ ν hf hg),generation hf,generation hg,← exp_add]
  unfold tagged
  rw [integral_add (hr.prod hf).integrable (hr'.prod hg).integrable,retention_integral hm hw]
  simp_rw [sub_mul,one_mul]
  rw [integral_sub hg.integrable (hr.prod hg).integrable,retention_integral hm hw,he,
    integral_add_measure hg.integrable hg.integrable]
  congr 1
  ring

variable [StandardBorelSpace Y] [Nonempty Y] {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    {φ : Y → ℝ} {u : Y → ℝ}

/-- The kernel used to sample a coarser mark is conditioned under the reference coupling. -/
def coarsen (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (φ : Y → ℝ) (x : X) :=
  ∫ y, φ y ∂ρ.condKernel x

theorem coarsen_range (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (hg : Subunit φ) :
    Subunit (coarsen ρ φ) := by
  refine ⟨hg.meas.stronglyMeasurable.integral_kernel.measurable, fun x =>
    ⟨integral_nonneg (fun y => (hg.range y).1),?_⟩⟩
  have h := integral_mono (μ:=ρ.condKernel x) hg.integrable (integrable_const 1)
    (show φ ≤ fun _ => (1:ℝ) from fun y => (hg.range y).2)
  simpa [coarsen] using h

/-- For a martingale coupling of mark intensities, forgetting the finer mark
pushes its signal-tilted process to exactly the coarser signal-tilted process. -/
theorem marking (hg : Subunit φ) (hw : Measurable w) (hw' : ∀ x, w x ∈ Set.Icc 0 a)
    (hu : Measurable u) (hu' : ∀ y, u y ∈ Set.Icc 0 a)
    (hm : ∀ ψ, Subunit ψ → (∫ z, w z.1 * ψ z.2 ∂ρ) = ∫ y, u y * ψ y ∂ρ.snd) :
    gen (tiltMeasure ρ.fst w) (coarsen ρ φ) = gen (tiltMeasure ρ.snd u) φ := by
  have iw : IsFiniteMeasure (tiltMeasure ρ.fst w) :=
    tilt_finite (Integrable.of_bound hw.aestronglyMeasurable a (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hw' x).1]; exact (hw' x).2)) (fun x => (hw' x).1)
  have iu : IsFiniteMeasure (tiltMeasure ρ.snd u) :=
    tilt_finite (Integrable.of_bound hu.aestronglyMeasurable a (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hu' y).1]; exact (hu' y).2)) (fun y => (hu' y).1)
  have hi : Integrable (fun z => w z.1 * φ z.2) ρ :=
    Integrable.of_bound ((hw.comp measurable_fst).mul
      (hg.meas.comp measurable_snd)).aestronglyMeasurable a (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw' _).1 (hg.range _).1)]
        exact (mul_le_of_le_one_right (hw' _).1 (hg.range _).2).trans (hw' _).2)
  rw [generation (coarsen_range ρ hg),generation hg,tilt_integral hw (fun x => (hw' x).1),
    tilt_integral hu (fun x => (hu' x).1),← hm φ hg,← Measure.integral_condKernel hi]
  simp only [coarsen,integral_const_mul]
end Sparse.Process
