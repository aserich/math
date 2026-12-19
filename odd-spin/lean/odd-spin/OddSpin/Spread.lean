module

public import OddSpin.Covariance
public import OddSpin.RS

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # Monotone likelihood ratio for two Gaussian variances -/

def pdf (t : ℝ) := gaussianPDFReal 0 t.toNNReal

variable {s t : ℝ} {f g : ℝ → ℝ}

lemma pdf_cont (t : ℝ) : Continuous (pdf t) := by
  unfold pdf; rw [gaussianPDFReal_def]; fun_prop

lemma pdf_pos (ht : 0 < t) (z : ℝ) : 0 < pdf t z :=
  gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr ht).ne'

lemma pdf_int (ht : 0 < t) (hf : EG f) : Integrable (fun z => pdf t z*f z) := by
  have h := hf.int t
  simp only [normal,gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr ht).ne'] at h
  have hh := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 t.toNNReal)
    (Eventually.of_forall (fun _ => gaussianPDF_lt_top))).mp h
  simpa only [smul_eq_mul,toReal_gaussianPDF,pdf] using hh

lemma pdf_heat (ht : 0 < t) (hf : EG f) :
    (∫ z, pdf t z*f z) = H t f 0 := by
  rw [H_eq ht.le hf.cont]
  simp only [zero_add,normal,pdf]
  exact (integral_gaussianReal_eq_integral_smul (f:=f) (Real.toNNReal_pos.mpr ht).ne').symm

lemma pdf_ratio {x y : ℝ} (hs : 0 < s) (hst : s < t) :
    pdf s y*pdf t x < pdf s x*pdf t y ↔ |x| < |y| := by
  have ht := hs.trans hst
  simp only [pdf,gaussianPDFReal_def,Real.coe_toNNReal _ hs.le,Real.coe_toNNReal _ ht.le,sub_zero]
  rw [mul_mul_mul_comm _ (exp _) _ (exp _),mul_mul_mul_comm _ (exp _) _ (exp _),
      mul_lt_mul_iff_right₀ (by positivity),← exp_add,← exp_add,exp_lt_exp,
      ← sq_lt_sq,← sub_pos (b:=x^2)]
  field_simp
  constructor
  · intro h
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hst.le)
    linarith
  intro h
  linarith [mul_pos (sub_pos.mpr hst) h]

theorem spread (hs : 0 < s) (hst : s < t)
    (hf : EG f) (hg : EG g) (hp : ∀ x, 0 < g x)
    (hm : ∀ x y, |x| ≤ |y| → f x ≤ f y) (hf' : f 0 < f 1) :
    H s (fun x => g x*f x) 0/H s g 0 < H t (fun x => g x*f x) 0/H t g 0 := by
  have ht := hs.trans hst
  let A := fun v x => pdf v x*g x
  have hA (v) : Continuous (A v) := (pdf_cont v).mul hg.cont
  have hi {v} (h : 0 < v) : Integrable (A v) := pdf_int h hg
  have hj {v} (h : 0 < v) : Integrable (fun x => A v x*f x) := by
    simpa only [A,mul_assoc] using pdf_int h (hg.mul hf)
  have hpos {v} (h : 0 < v) : 0 < ∫ x, A v x := by
    unfold A
    rw [pdf_heat h hg]
    exact H_pos _ _ hg hp
  have he (x y) : A s y*A t x < A s x*A t y ↔ |x| < |y| := by
    unfold A
    rw [mul_mul_mul_comm _ (g y), mul_mul_mul_comm _ (g x),mul_comm (g y),
      mul_lt_mul_iff_left₀ (mul_pos (hp x) (hp y))]
    exact pdf_ratio hs hst
  have hh := strict_ratio hf.cont (hA s) (hA t) (hi hs) (hi ht) (hj hs) (hj ht) (hpos hs) (hpos ht)
    (fun x y h => ⟨hm _ _ h,le_of_not_gt (fun h' => h.not_gt ((he y x).mp h'))⟩)
    ⟨0,1,hf',(he 0 1).mpr (by norm_num)⟩
  unfold A at hh
  simp only [mul_assoc] at hh
  rw [pdf_heat hs (hg.mul hf),pdf_heat hs hg,pdf_heat ht (hg.mul hf),pdf_heat ht hg] at hh
  exact hh

end
end OddSpin.Heat
