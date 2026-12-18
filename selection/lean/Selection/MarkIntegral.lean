module
public import Selection.Channel
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! The reference Poisson experiment on actual lists of Borel marks. -/
@[expose] public section
open Real MeasureTheory Selection
open scoped ENNReal
noncomputable section
namespace Sparse.Process

variable {X S : Type} [MeasurableSpace X] {ξ : Measure X}
  {v : X → S → ℝ} {L : Rate S} {b : ℝ}

abbrev Sample (X : Type) := Σ k : ℕ, Fin k → X
abbrev inList (k : ℕ) : (Fin k → X) → Sample X := fun x => ⟨k,x⟩

theorem inList_measurable (k : ℕ) : Measurable (inList (X := X) k) :=
  fun _ h => MeasurableSpace.measurableSet_iInf.mp h k

theorem measurable_sample {Y : Type} [MeasurableSpace Y] {f : Sample X → Y}
    (h : ∀ k, Measurable (f ∘ inList k)) : Measurable f :=
  fun _ hr => MeasurableSpace.measurableSet_iInf.mpr fun k => h k hr

def term (ξ : Measure X) (k : ℕ) : Measure (Sample X) :=
  ENNReal.ofReal (exp (-ξ.real Set.univ) / k.factorial) •
    (Measure.pi (fun _ : Fin k => ξ)).map (inList k)

def poisson (ξ : Measure X) : Measure (Sample X) := Measure.sum (term ξ)

variable [IsFiniteMeasure ξ]

theorem term_mass (k : ℕ) : term ξ k Set.univ =
    ENNReal.ofReal (exp (-ξ.real Set.univ) * (ξ.real Set.univ ^ k / k.factorial)) := by
  rw [term,smul_apply,Measure.map_apply (inList_measurable k) MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show ∀ x y z : ℝ, x * (y / z) = x / z * y from fun x y z => by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

instance : IsProbabilityMeasure (poisson ξ) where
  measure_univ := by
    rw [poisson,Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [term_mass]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((exp_series _).summable.mul_left _), tsum_mul_left,(exp_series _).tsum_eq,
      ← exp_add,neg_add_cancel,exp_zero,ENNReal.ofReal_one]

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
structure Realizes (ξ : Measure X) (v : X → S → ℝ) (L : Rate S) : Prop where
  ct : Continuous v
  nn : ∀ x, 0 ≤ v x
  integral : ∀ f, Continuous f → L f = ∫ x, f (v x) ∂ξ

omit [IsFiniteMeasure ξ] [CompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
theorem Realizes.mass_eq (r : Realizes ξ v L) : Selection.mass L = ξ.real Set.univ := by
  rw [Selection.mass,r.integral _ continuous_const,integral_const,smul_eq_mul,mul_one]

theorem integral_cons (k : ℕ) (g : (Fin (k+1) → X) → ℝ) (hg : Continuous g) :
    (∫ y, g y ∂Measure.pi (fun _ : Fin (k+1) => ξ)) =
    ∫ x, (∫ y, g (Fin.cons x y) ∂Measure.pi (fun _ : Fin k => ξ)) ∂ξ := by
  rw [← (measurePreserving_piFinSuccAbove (α := fun _ : Fin (k+1) => X) (fun _ => ξ) 0).symm.integral_comp' g]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_zero']
  exact integral_prod _ ((hg.comp (consWord_ct k)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

theorem Realizes.integral_batch (r : Realizes ξ v L) (hl : Regular L) (k : ℕ)
    (g : (Fin k → S → ℝ) → ℝ) (hg : Continuous g) :
    (∫ xs, g (v ∘ xs) ∂Measure.pi (fun _ : Fin k => ξ)) = batch L k g := by
  induction k with
  | zero =>
    have he : (fun xs : Fin 0 → X => g (v ∘ xs)) = fun _ => g Fin.elim0 :=
      funext fun _ => congrArg g (Subsingleton.elim _ _)
    rw [he,integral_const,Measure.real_def, Measure.pi_univ]
    simp [batch]
  | succ k ih =>
    rw [integral_cons k (fun xs => g (v ∘ xs)) (hg.comp (continuous_pi fun j => r.ct.comp (continuous_apply j))),
      batch,r.integral (fun x => batch L k fun y => g (Fin.cons x y)) ((hl.batch_reg k).vary (f := fun x y => g (Fin.cons x y)) (hg.comp (consWord_ct k)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← ih (fun y => g (Fin.cons (v x) y)) (hg.comp ((consWord_ct k).comp (continuous_const.prodMk continuous_id)))]
    congr 1
    ext y
    apply congrArg g
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp


/-- Unnormalised weights, including the no-event factor. -/
def weights (L : Rate S) (v : X → S → ℝ) (u : S → ℝ) (s : Sample X) : S → ℝ :=
  u * drift L * word (v ∘ s.2)

omit [IsFiniteMeasure ξ] [CompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    [MeasurableSpace X] in
theorem weights_ct (L : Rate S) (hv : Continuous v) (u : S → ℝ) (k : ℕ) :
    Continuous (weights L v u ∘ inList k) :=
  continuous_const.mul ((word_ct k).comp (continuous_pi fun j => hv.comp (continuous_apply j)))

omit [IsFiniteMeasure ξ] [CompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
theorem Realizes.nonnegative (r : Realizes ξ v L) {u : S → ℝ} (hu : 0 ≤ u) (s : Sample X) :
    0 ≤ weights L v u s :=
  fun i => mul_nonneg (mul_nonneg (hu i) (drift_nn _ i))
    (Finset.prod_nonneg fun _ _ => r.nn _ i)

variable {f : (S → ℝ) → ℝ}
omit [IsFiniteMeasure ξ] [CompactSpace X] in
theorem Realizes.measurable (r : Realizes ξ v L) (u : S → ℝ) (hf : Continuous f) :
    Measurable (f ∘ weights L v u) :=
  measurable_sample fun k => (hf.comp (weights_ct L r.ct u k)).measurable

theorem Realizes.integral_term (r : Realizes ξ v L) (hl : Regular L) (hf : Continuous f)
    (u : S → ℝ) (k : ℕ) :
    (∫ s, f (weights L v u s) ∂term ξ k) =
      exp (-mass L) * series L f (u * drift L) k := by
  rw [term,integral_smul_measure,integral_map (f := fun s => f (weights L v u s)) (inList_measurable k).aemeasurable
    (r.measurable u hf).aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  change _ * (∫ x, f (u * drift L * word (v ∘ x)) ∂Measure.pi (fun _ : Fin k => ξ)) = _
  rw [r.integral_batch hl k (fun y => f (u * drift L * word y))
    (hf.comp (continuous_const.mul (word_ct k))),r.mass_eq,series,steps]
  ring

variable [Fintype S]
theorem Realizes.integrable (r : Realizes ξ v L) (hl : Valid L b) (hf : Growth f)
    (u : S → ℝ) : Integrable (fun s => f (weights L v u s)) (poisson ξ) := by
  apply integrable_sum_measure
  · intro k
    unfold term
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [integrable_map_measure (g := fun s => f (weights L v u s)) (r.measurable u hf.ct).aestronglyMeasurable
      (inList_measurable k).aemeasurable]
    exact (hf.ct.comp (weights_ct L r.ct u k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · have hn : Growth fun x => ‖f x‖ := by
      obtain ⟨C,hC,h⟩ := hf.quad
      refine ⟨hf.ct.norm,C,hC,fun {_} ha {_} hu => ?_⟩
      simpa only [Real.norm_eq_abs,abs_abs] using h ha hu
    exact ((hl.series_sm hn (u * drift L)).mul_left (exp (-mass L))).congr
      fun k => (r.integral_term hl.toRegular hn.ct u k).symm

theorem Realizes.observe_eq (r : Realizes ξ v L) (hl : Valid L b) (hf : Growth f)
    (u : S → ℝ) : (∫ s, f (weights L v u s) ∂poisson ξ) = observe L f u := by
  rw [poisson,integral_sum_measure (r.integrable hl hf u),observe,evolve,← tsum_mul_left]
  exact tsum_congr fun k => r.integral_term hl.toRegular hf.ct u k

end Sparse.Process
