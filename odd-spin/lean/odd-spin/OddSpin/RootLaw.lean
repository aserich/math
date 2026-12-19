module

public import OddSpin.Uniform
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# One-step trials

A root and a descendant use independent probability spaces. Conditional
on the two seeds, a draw is ± X with conditional sign mean t. Thus t = 0
represents a conditionally symmetric trial, with no regularity assumption
on the root law. Taking a signed X, instead of an absolute value, gives
the same representation. It is useful for the tilted Gaussian limit.
-/

open MeasureTheory Matrix
namespace OddSpin.OneStep
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Quenched and within-root seeds. The latter can be a single uniform draw. -/
structure Base (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S] where
  outer : Measure Ω
  inner : Measure S
  [outer_prob : IsProbabilityMeasure outer]
  [inner_prob : IsProbabilityMeasure inner]
  spin : Ω → S → ℝ
  meas : Measurable (Function.uncurry spin)
  bound : ∀ w s, |spin w s| ≤ 1

attribute [instance] Base.outer_prob Base.inner_prob

/-- A tilted draw has sign probabilities (1 ± t)/2. -/
structure Tilt (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S] where
  bias : Ω → S → ℝ
  meas : Measurable (Function.uncurry bias)
  bound : ∀ w s, |bias w s| ≤ 1

instance : Zero (Tilt Ω S) where
  zero := ⟨fun _ _ => 0, measurable_const, fun _ _ => by norm_num⟩

@[simp] lemma Tilt.zero_bias (w : Ω) (s : S) : (0 : Tilt Ω S).bias w s = 0 := rfl

variable {A : Type*} [MeasurableSpace A] (X : Base Ω S) (t : Tilt Ω S)

@[fun_prop] lemma Base.meas_spin {w : A → Ω} {s : A → S} (hw : Measurable w)
    (hs : Measurable s) : Measurable (fun i => X.spin (w i) (s i)) :=
  X.meas.comp (hw.prodMk hs)

@[fun_prop] lemma Tilt.meas_bias {w : A → Ω} {s : A → S} (hw : Measurable w)
    (hs : Measurable s) : Measurable (fun i => t.bias (w i) (s i)) :=
  t.meas.comp (hw.prodMk hs)

theorem meas_int {μ : Measure S} [SFinite μ] {f : Ω → S → ℝ}
    (hf : Measurable (fun p : Ω × S => f p.1 p.2)) :
    Measurable (fun w => ∫ s, f w s ∂μ) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

theorem int_bdd {μ : Measure S} [IsFiniteMeasure μ] {f : S → ℝ}
    (hf : Measurable f) {C : ℝ} (h : ∀ i, |f i| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun i => (Real.norm_eq_abs _).trans_le (h i))

def mom (j : ℕ) (w : Ω) := ∫ s, (X.spin w s)^(2*j) ∂X.inner

def oddMom (j : ℕ) (w : Ω) := ∫ s, t.bias w s * (X.spin w s)^j ∂X.inner

@[fun_prop] lemma mom_meas (j : ℕ) : Measurable (mom X j) := by
  unfold mom
  apply meas_int
  fun_prop

lemma mom_bound (j : ℕ) (w : Ω) : |mom X j w| ≤ 1 := by
  rw [mom, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := 1) ?_) (by simp)
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (X.bound w s)

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Fin 3 → Vec

def energy (v : Vec) := ∑ i, v i ^ 2
def form (A : Mat) (v : Vec) := ∑ i, v i * (Matrix.of A *ᵥ v) i
def strong (κ : ℝ) (A : Mat) := ∀ v, κ * energy v ≤ form A v
def gram (w : Ω) : Mat := fun i j => mom X (i.val+j.val+1) w
def good (κ : ℝ) : Set Ω := {w | strong κ (gram X w)}

@[fun_prop] lemma gram_meas : Measurable (gram X) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => mom_meas X _

lemma closed_strong (κ : ℝ) : IsClosed {A : Mat | strong κ A} := by
  simp only [strong, Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_le continuous_const ?_
  simp only [form, mulVec, dotProduct, of_apply]
  fun_prop

lemma good_meas (κ : ℝ) : MeasurableSet (good X κ) :=
  gram_meas X (closed_strong κ).measurableSet

lemma energy_nonneg (v : Vec) : 0 ≤ energy v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma coor_le (v : Vec) (i : Fin 3) : v i ^ 2 ≤ energy v :=
  Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma mulVec_unit {A : Mat} {κ : ℝ} (hκ : 0 < κ) (hA : strong κ A) :
    IsUnit (Matrix.of A).det := by
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro v w h
  have hz : Matrix.of A *ᵥ (v-w) = 0 := by rw [mulVec_sub, h, sub_self]
  have hle := hA (v-w)
  simp only [form, hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hle
  ext i
  have hi := coor_le (v-w) i
  rw [Pi.sub_apply] at hi
  have he : energy (v-w) ≤ 0 := nonpos_of_mul_nonpos_right hle hκ
  nlinarith [sq_nonneg (v i-w i)]

def coeff (A : Mat) (v : Vec) := (Matrix.of A)⁻¹ *ᵥ v

lemma coeff_solve {A : Mat} {κ : ℝ} (hκ : 0 < κ) (hA : strong κ A) (v : Vec) :
    Matrix.of A *ᵥ coeff A v = v := by
  rw [coeff, mulVec_mulVec, mul_nonsing_inv _ (mulVec_unit hκ hA), one_mulVec]

lemma coeff_meas (v : Vec) (i : Fin 3) : Measurable (fun A : Mat => coeff A v i) := by
  have ho : Continuous (Matrix.of : Mat → Matrix (Fin 3) (Fin 3) ℝ) :=
    continuous_matrix fun _ _ => by simp only [of_apply]; fun_prop
  have hd := ho.matrix_det.measurable
  have ha (j : Fin 3) := (ho.matrix_adjugate.matrix_elem i j).measurable
  simp only [coeff, Matrix.inv_def, Ring.inverse_eq_inv, mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ => (hd.inv.mul (ha j)).mul measurable_const

lemma coeff_energy {A : Mat} {κ : ℝ} (hκ : 0 < κ) (hA : strong κ A) (v : Vec) :
    κ ^ 2 * energy (coeff A v) ≤ energy v := by
  have hu := hA (coeff A v)
  rw [form, coeff_solve hκ hA v] at hu
  have he := energy_nonneg (coeff A v)
  rcases he.eq_or_lt with h|h
  · rw [← h, mul_zero]; exact energy_nonneg v
  apply le_of_mul_le_mul_right _ h
  calc
    _ = (κ * energy (coeff A v))^2 := by ring
    _ ≤ (∑ i, coeff A v i * v i)^2 := pow_le_pow_left₀ (by positivity) hu _
    _ ≤ _ := by rw [mul_comm (energy v)]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end
end OddSpin.OneStep
