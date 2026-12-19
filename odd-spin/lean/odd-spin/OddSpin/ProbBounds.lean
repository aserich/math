module

public import OddSpin.Groups

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
noncomputable section

/-! Uniform integration bounds and finite Jensen for the quenched signs. -/

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {f g : S → ℝ} {x y : ℝ}

lemma int_between (hf : Measurable f) (h : ∀ s, f s ∈ Set.Icc x y) :
    Integrable f μ := by
  refine int_bdd hf (C := |x|+|y|) fun i => abs_le.mpr ⟨?_,?_⟩
  · linarith [(h i).1, neg_le_abs x, abs_nonneg y]
  · linarith [(h i).2, le_abs_self y, abs_nonneg x]

lemma int_low (hf : Integrable f μ) (h : ∀ i, x ≤ f i) : x ≤ ∫ s, f s ∂μ := by
  simpa using integral_mono (integrable_const x) hf h

lemma int_high (hf : Integrable f μ) (h : ∀ i, f i ≤ y) : (∫ s, f s ∂μ) ≤ y := by
  simpa using integral_mono hf (integrable_const y) h

lemma int_mem (μ : Measure S) [IsProbabilityMeasure μ] (hf : Measurable f)
    (h : ∀ s, f s ∈ Set.Icc x y) :
    (∫ s, f s ∂μ) ∈ Set.Icc x y :=
  ⟨int_low (int_between hf h) (fun i => (h i).1),
   int_high (int_between hf h) (fun i => (h i).2)⟩

lemma log_mem (hx : 0 < x) {z : ℝ} (hz : z ∈ Set.Icc x y) :
    Real.log z ∈ Set.Icc (Real.log x) (Real.log y) :=
  ⟨Real.log_le_log hx hz.1, Real.log_le_log (hx.trans_le hz.1) hz.2⟩

lemma mix_mem {t u v : ℝ} (ht : |t| ≤ 1) (hu : u ∈ Set.Icc x y)
    (hv : v ∈ Set.Icc x y) : mix t u v ∈ Set.Icc x y :=
  ⟨mix_lo ht hu.1 hv.1,mix_hi ht hu.2 hv.2⟩

lemma power_mem {t m : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hy : 1 ≤ y)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : t ∈ Set.Icc x y) :
    t ^ m ∈ Set.Icc x y := by
  have h₁ := Real.rpow_le_rpow hx.le ht.1 hm
  have h₂ := Real.rpow_le_rpow (hx.le.trans ht.1) ht.2 hm
  exact ⟨le_trans (by simpa using Real.rpow_le_rpow_of_exponent_ge hx hx' hm') h₁,
    h₂.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hy hm')⟩

lemma convex_mem {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw' : ∑ i, w i = 1) (hf : ∀ i, f i ∈ Set.Icc x y) :
    (∑ i, w i * f i) ∈ Set.Icc x y := by
  constructor
  · calc x = ∑ i, w i*x := by rw [← Finset.sum_mul,hw',one_mul]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (hw i)
  · calc _ ≤ ∑ i, w i*y := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hw i)
         _ = y := by rw [← Finset.sum_mul,hw',one_mul]

lemma log_jensen {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw' : ∑ i, w i = 1) (hf : ∀ i, 0 < f i) {v : ℝ} (hv : 0 < v)
    (he : ∑ i, w i * f i = v) : ∑ i, w i * Real.log (f i) ≤ Real.log v := by
  calc
    _ ≤ ∑ i, w i * (f i / v - 1 + Real.log v) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have h := Real.log_le_sub_one_of_pos (div_pos (hf i) hv)
      rw [Real.log_div (hf i).ne' hv.ne'] at h
      linarith
    _ = _ := by
      simp only [mul_add, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, he, hw', div_self hv.ne']
      ring

def avg4 (a b c d : ℝ) := (a+b+c+d)/4

lemma avg4_mem {a b c d : ℝ} (ha : a ∈ Set.Icc x y) (hb : b ∈ Set.Icc x y)
    (hc : c ∈ Set.Icc x y) (hd : d ∈ Set.Icc x y) :
    avg4 a b c d ∈ Set.Icc x y := by
  unfold avg4
  simp only [Set.mem_Icc] at *
  constructor <;> linarith

@[fun_prop] lemma meas_avg4 {a b c d : S → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) :
    Measurable (fun w => avg4 (a w) (b w) (c w) (d w)) := by unfold avg4; fun_prop

omit [IsProbabilityMeasure μ] in
theorem integral_avg4 {a b c d : S → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) :
    (∫ i, avg4 (a i) (b i) (c i) (d i) ∂μ) =
      avg4 (∫ i, a i ∂μ) (∫ i, b i ∂μ) (∫ i, c i ∂μ) (∫ i, d i ∂μ) := by
  unfold avg4
  rw [integral_div, integral_add (f := fun i => a i+b i+c i) ((ha.add hb).add hc) hd, integral_add (f := fun i => a i+b i) (ha.add hb) hc,
    integral_add ha hb]

omit [IsProbabilityMeasure μ] in
theorem integral_cross {a b c d : S → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) :
    (∫ i, Twist.cross (a i) (b i) (c i) (d i) ∂μ) =
      Twist.cross (∫ i, a i ∂μ) (∫ i, b i ∂μ) (∫ i, c i ∂μ) (∫ i, d i ∂μ) := by
  unfold Twist.cross
  rw [integral_div, integral_add (f := fun i => a i-b i-c i) ((ha.sub hb).sub hc) hd, integral_sub (f := fun i => a i-b i) (ha.sub hb) hc,
    integral_sub ha hb]

end
end OddSpin.OneStep
