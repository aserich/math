module
public import Selection.MarkIntegral

/-! Conditional signal intensities and the likelihood of an observed Poisson list. -/
@[expose] public section
open Real MeasureTheory Selection
open scoped ENNReal
noncomputable section
namespace Sparse.Process

variable {X S : Type} [MeasurableSpace X] {ξ : Measure X}
  {v : X → S → ℝ} {L : Rate S} {b : ℝ} {f : X → ℝ}

def tiltMeasure (ξ : Measure X) (f : X → ℝ) : Measure X :=
  ξ.withDensity fun x => ENNReal.ofReal (f x)

theorem tilt_apply (hf : Integrable f ξ) (hp : ∀ x, 0 ≤ f x) {E : Set X}
    (hE : MeasurableSet E) : tiltMeasure ξ f E = ENNReal.ofReal (∫ x in E, f x ∂ξ) := by
  rw [tiltMeasure,withDensity_apply _ hE,ofReal_integral_eq_lintegral_ofReal
    hf.integrableOn (Filter.Eventually.of_forall hp)]

theorem tilt_finite (hf : Integrable f ξ) (hp : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (tiltMeasure ξ f) :=
  ⟨by rw [tilt_apply hf hp MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem tilt_map {Y : Type} [MeasurableSpace Y] {i : X → Y} {g : Y → ℝ}
    (hi : Measurable i) (hg : Measurable g) :
    tiltMeasure (ξ.map i) g = (tiltMeasure ξ (g ∘ i)).map i := by
  ext s hs
  rw [tiltMeasure,withDensity_apply _ hs,setLIntegral_map hs hg.ennreal_ofReal hi,
    Measure.map_apply hi hs,tiltMeasure,withDensity_apply _ (hi hs)]
  rfl

variable [IsFiniteMeasure ξ] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]

theorem tilt_product (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (k : ℕ) :
    Measure.pi (fun _ : Fin k => tiltMeasure ξ f) =
    tiltMeasure (Measure.pi (fun _ : Fin k => ξ)) (fun xs => ∏ i, f (xs i)) := by
  have ha : Integrable f ξ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have := tilt_finite ha hp
  refine Measure.pi_eq fun t ht => ?_
  have hct : Continuous (fun xs : Fin k → X => ∏ i, f (xs i)) :=
    continuous_finsetProd _ fun i _ => hf.comp (continuous_apply i)
  rw [tilt_apply (hct.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun xs => Finset.prod_nonneg fun _ _ => hp _) (MeasurableSet.univ_pi ht),
    Measure.restrict_pi_pi (fun _ => ξ) t, integral_fintype_prod_eq_prod (fun _ => f),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hp)]
  exact Finset.prod_congr rfl fun i _ => (tilt_apply ha hp (ht i)).symm

omit [SecondCountableTopology X] in
theorem Realizes.integrable_coord (r : Realizes ξ v L) (i : S) :
    Integrable (fun x => v x i) ξ :=
  ((continuous_apply i).comp r.ct).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [SecondCountableTopology X] in
theorem Realizes.signal_finite (r : Realizes ξ v L) (i : S) :
    IsFiniteMeasure (tiltMeasure ξ fun x => v x i) :=
  tilt_finite (r.integrable_coord i) (fun x => r.nn x i)

omit [SecondCountableTopology X] in
theorem Realizes.signal_mass (r : Realizes ξ v L) (i : S) :
    (tiltMeasure ξ fun x => v x i).real Set.univ = L (fun w => w i) := by
  rw [Measure.real_def,tilt_apply (r.integrable_coord i) (fun x => r.nn x i) MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.toReal_ofReal (integral_nonneg (fun x => r.nn x i)),
    r.integral _ (continuous_apply i)]

theorem Realizes.conditional (r : Realizes ξ v L) (hl : Regular L) (i : S) :
    poisson (tiltMeasure ξ fun x => v x i) =
      tiltMeasure (poisson ξ) (fun y => weights L v 1 y i) := by
  conv_rhs => unfold tiltMeasure poisson
  rw [poisson,withDensity_sum]
  congr 1
  funext k
  let c := fun x => v x i
  have hc : Continuous c := (continuous_apply i).comp r.ct
  let m := Measure.pi (fun _ : Fin k => ξ)
  let w := fun xs : Fin k → X => ∏ j, c (xs j)
  have hw : Measurable w := (continuous_finsetProd _ fun j _ =>
    hc.comp (continuous_apply j)).measurable
  let d := drift L i
  have hw' : (fun y => ENNReal.ofReal (weights L v 1 (inList k y) i)) =
      ENNReal.ofReal d • (fun y => ENNReal.ofReal (w y)) := by
    funext y
    simp only [weights,Pi.mul_apply,one_mul,Pi.smul_apply,smul_eq_mul,
      ENNReal.ofReal_mul (drift_nn L i)]
    rfl
  rw [term,term,withDensity_smul_measure]
  change _ = _ • tiltMeasure _ (fun y => weights L v 1 y i)
  rw [tilt_map (inList_measurable k) (show Measurable (fun y => weights L v 1 y i) from r.measurable 1 (continuous_apply i))]
  change _ = _ • (m.withDensity fun y => ENNReal.ofReal (weights L v 1 (inList k y) i)).map _
  rw [hw', withDensity_smul _ hw.ennreal_ofReal, Measure.map_smul _
    (inList_measurable k).aemeasurable,smul_smul,tilt_product hc (fun x => r.nn x i),
    ← ENNReal.ofReal_mul (by positivity),r.signal_mass]
  congr 1
  rw [show d = exp (mass L - L (fun v => v i)) from hl.drift_eq i,r.mass_eq,
    div_mul_eq_mul_div,← exp_add]
  ring_nf
end Sparse.Process
