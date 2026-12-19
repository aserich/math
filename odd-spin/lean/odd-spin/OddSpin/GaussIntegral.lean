module

public import OddSpin.Growth

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal
namespace OddSpin.Heat
noncomputable section
open OneStep

/-!
# Integration by parts and convolution for the real heat kernel

No stochastic calculus is used. The integration by parts on the full
line follows from integrability of the three products.
-/

def φ := gaussianPDFReal 0 1

lemma deriv_φ (z : ℝ) : HasDerivAt φ (-(φ z*z)) z := by
  have h := (((((hasDerivAt_id' z).sub_const (0:ℝ)).pow 2).neg).div_const
    (2*((1:ℝ≥0):ℝ))).exp.const_mul (Real.sqrt (2*π*((1:ℝ≥0):ℝ)))⁻¹
  unfold φ
  rw [gaussianPDFReal_def]
  convert h using 1
  simp
  ring

variable {f g : ℝ → ℝ} {v s t : ℝ}

lemma density (h : Integrable f (normal 1)) :
    Integrable (fun z => φ z * f z) volume := by
  simp only [normal,Real.toNNReal_one,gaussianReal_of_var_ne_zero 0 one_ne_zero] at h
  have hh := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (Eventually.of_forall (fun _ => gaussianPDF_lt_top))).mp h
  simpa only [smul_eq_mul,toReal_gaussianPDF,φ] using hh

lemma integral_density (f : ℝ → ℝ) :
    (∫ z, f z ∂normal 1) = ∫ z, φ z * f z := by
  simp only [normal,Real.toNNReal_one,φ]
  exact integral_gaussianReal_eq_integral_smul one_ne_zero

theorem stein (hf : EG f) (hg : EG g) (hd : ∀ z, HasDerivAt f (g z) z) :
    (∫ z, z * f z ∂normal 1) = ∫ z, g z ∂normal 1 := by
  have he : Integrable (fun z => -(φ z*z) * f z) := by
    simp only [neg_mul,mul_assoc]
    exact (density ((eg_id.mul hf).int 1)).neg
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (v := f)
    (u' := fun z => -(φ z*z)) (v' := g) (fun z _ => deriv_φ z)
    (fun z _ => hd z) (density (hg.int 1)) he (density (hf.int 1))
  rw [integral_density,integral_density,hh]
  simp only [neg_mul,mul_assoc,integral_neg,neg_neg]

lemma scaled (hv : 0 ≤ v) :
    (normal 1).map (fun z => √v*z) = normal v := by
  rw [normal,normal,Real.toNNReal_one,gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt hv,Real.coe_toNNReal _ hv]

lemma scaled_integral (hv : 0 ≤ v) (hf : Continuous f) :
    (∫ z, f (√v*z) ∂normal 1) = ∫ z, f z ∂normal v := by
  rw [← scaled hv,integral_map_of_stronglyMeasurable (by fun_prop) hf.stronglyMeasurable]

def H (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ z, f (x+√t*z) ∂normal 1

theorem H_eq (ht : 0 ≤ t) (hf : Continuous f) (x : ℝ) :
    H t f x = ∫ z, f (x+z) ∂normal t :=
  scaled_integral (f := fun z => f (x+z)) ht (hf.comp (by fun_prop : Continuous fun z => x+z))

@[simp] lemma H_zero (x : ℝ) (f : ℝ → ℝ) : H 0 f x = f x := by simp [H]

@[simp] lemma H_const (t x c : ℝ) : H t (fun _ => c) x = c := by simp [H]

lemma H_mul (t x c : ℝ) (f : ℝ → ℝ) : H t (fun z => c*f z) x = c*H t f x :=
  integral_const_mul _ _

lemma H_add (t x : ℝ) (hf : EG f) (hg : EG g) :
    H t (fun z => f z+g z) x = H t f x + H t g x :=
  integral_add ((hf.affine _ _).int _) ((hg.affine _ _).int _)

lemma H_sub (t x : ℝ) (hf : EG f) (hg : EG g) :
    H t (fun z => f z-g z) x = H t f x - H t g x :=
  integral_sub ((hf.affine _ _).int _) ((hg.affine _ _).int _)

lemma H_mono (t x : ℝ) (hf : EG f) (hg : EG g) (h : ∀ y, f y ≤ g y) :
    H t f x ≤ H t g x :=
  integral_mono ((hf.affine _ _).int _) ((hg.affine _ _).int _) fun _ => h _

lemma H_pos (t x : ℝ) (hf : EG f) (h : ∀ y, 0 < f y) :
    0 < H t f x := by
  have := normal_full (by norm_num : (0:ℝ) < 1)
  exact integral_pos_of_integrable_nonneg_ne_zero
    (hf.affine _ _).cont ((hf.affine _ _).int 1) (fun _ => (h _).le) (h (x+√t*0)).ne'

lemma normal_add (hs : 0 ≤ s) (ht : 0 ≤ t) :
    normal s ∗ normal t = normal (s+t) := by
  unfold normal
  rw [gaussianReal_conv_gaussianReal,zero_add,Real.toNNReal_add hs ht]

theorem semigroup (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : EG f)
    (hc : Continuous (H t f)) (x : ℝ) : H s (H t f) x = H (s+t) f x := by
  have h : Integrable (fun z => f (x+z)) (normal s ∗ normal t) := by
    rw [normal_add hs ht]; exact (hf.shift x).int _
  rw [H_eq hs hc,H_eq (add_nonneg hs ht) hf.cont,← normal_add hs ht,integral_conv h]
  simp only [H_eq ht hf.cont, add_assoc]

end
end OddSpin.Heat
