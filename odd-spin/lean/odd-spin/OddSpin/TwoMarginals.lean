module

public import OddSpin.PairPowers

@[expose] public section
open MeasureTheory Filter
namespace OddSpin.Replica
noncomputable section

/-! Estimates for two, possibly overlapping, restrictions of a sampled tree.
Independence would give the wrong Hessian here. -/

def unit : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)

instance unit_prob : IsProbabilityMeasure unit where
  measure_univ := by simp [unit]

structure PairLaw (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  left : Ω → ℝ
  right : Ω → ℝ
  fst : MeasurePreserving left law unit
  snd : MeasurePreserving right law unit

def diag : PairLaw ℝ :=
  ⟨unit,id,id,MeasurePreserving.id _,MeasurePreserving.id _⟩

variable {Ω : Type*} [MeasurableSpace Ω]

lemma avg_map {ν : Measure Ω} {π : Ω → ℝ} (hp : MeasurePreserving π ν unit)
    {f : ℝ → ℝ} (hf : Integrable f unit) :
    (∫ t, f (π t) ∂ν) = ∫ s, f s ∂unit := by
  have hm := hf.aestronglyMeasurable
  rw [← hp.map_eq] at hm ⊢
  exact (integral_map hp.measurable.aemeasurable hm).symm

lemma lift_ae {ν : Measure Ω} {π : Ω → ℝ} (hp : MeasurePreserving π ν unit)
    {P : ℝ → Prop} (h : ∀ᵐ t ∂unit, P t) : ∀ᵐ w ∂ν, P (π w) := by
  rw [← hp.map_eq] at h
  exact ae_of_ae_map hp.measurable.aemeasurable h

def sq (v : ℝ → ℝ) := ∫ t, v t ^ 2 ∂unit

lemma sq_nonneg' (v : ℝ → ℝ) : 0 ≤ sq v :=
  integral_nonneg fun t => sq_nonneg (v t)

variable (K : PairLaw Ω) {u v h : ℝ → ℝ} {f g : Ω → ℝ} {κ δ ρ : ℝ}

def PairLaw.major (v : ℝ → ℝ) (t : Ω) := (v (K.left t)^2 + v (K.right t)^2)/2

lemma PairLaw.major_int (hv : Integrable (fun s => v s ^ 2) unit) :
    Integrable (K.major v) K.law :=
  ((K.fst.integrable_comp_of_integrable hv).add
    (K.snd.integrable_comp_of_integrable hv)).div_const _

lemma PairLaw.major_eq (hv : Integrable (fun s => v s ^ 2) unit) :
    (∫ t, K.major v t ∂K.law) = sq v := by
  have hl : Integrable (fun w => v (K.left w)^2) K.law := K.fst.integrable_comp_of_integrable hv
  have hr : Integrable (fun w => v (K.right w)^2) K.law := K.snd.integrable_comp_of_integrable hv
  simp only [major]
  rw [integral_div,integral_add hl hr,avg_map K.fst hv, avg_map K.snd hv]
  unfold sq
  ring

lemma young_abs (x y : ℝ) : |x| * |y| ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

def PairLaw.eval (f : Ω → ℝ) (u v : ℝ → ℝ) :=
  ∫ w, f w * u (K.left w) * v (K.right w) ∂K.law

lemma PairLaw.eval_int (hv : Integrable (fun s => v s ^ 2) unit)
    (hu : Measurable u) (hv' : Measurable v) (hf : Measurable f)
    (hm : ∀ᵐ w ∂K.law, |f w| ≤ 1) (hκ : 0 ≤ κ)
    (hb : ∀ᵐ s ∂unit, |u s| ≤ κ * |v s|) :
    Integrable (fun w => f w * u (K.left w) * v (K.right w)) K.law := by
  refine ((K.major_int hv).const_mul κ).mono'
    ((hf.mul (hu.comp K.fst.measurable)).mul
      (hv'.comp K.snd.measurable)).aestronglyMeasurable ?_
  filter_upwards [hm,lift_ae K.fst hb] with w hw hs
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  calc
    _ ≤ 1 * (κ * |v (K.left w)|) * |v (K.right w)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw hs (abs_nonneg _) zero_le_one) (abs_nonneg _)
    _ = κ * (|v (K.left w)| * |v (K.right w)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (young_abs _ _) hκ

lemma product_error {F G H U V : ℝ}
    (hf : |F| ≤ 1) (hfg : U ≠ 0 → |F-G| ≤ ρ) (hu : |U| ≤ |V|)
    (hl : |H - κ*U| ≤ δ * |V|) (hk : 0 ≤ κ) (hr : 0 ≤ ρ) :
    |F*H-κ*(G*U)| ≤ (δ+κ*ρ)*|V| := by
  rw [show F*H-κ*(G*U) = F*(H-κ*U)+κ*((F-G)*U) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hk]
  have h₁ := mul_le_mul hf hl (abs_nonneg _) zero_le_one
  have hp : |F-G| * |U| ≤ ρ * |V| := by
    by_cases h : U = 0
    · rw [h,abs_zero,mul_zero]; exact mul_nonneg hr (abs_nonneg _)
    · exact mul_le_mul (hfg h) hu (abs_nonneg _) hr
  have h₂ := mul_le_mul_of_nonneg_left hp hk
  linarith

theorem PairLaw.perturb (hv : Integrable (fun s => v s ^ 2) unit)
    (hu : Measurable u) (hv' : Measurable v) (hh : Measurable h)
    (hf : Measurable f) (hg : Measurable g) (hk : 0 ≤ κ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ)
    (hb : ∀ᵐ s ∂unit, |u s| ≤ |v s|)
    (he : ∀ᵐ s ∂unit, |h s - κ * u s| ≤ δ * |v s|)
    (hm : ∀ᵐ w ∂K.law, |f w| ≤ 1)
    (hn : ∀ᵐ w ∂K.law, |g w| ≤ 1)
    (herr : ∀ᵐ w ∂K.law, u (K.left w) ≠ 0 → |f w-g w| ≤ ρ) :
    |K.eval f h v - κ * K.eval g u v| ≤ (δ+κ*ρ)*sq v := by
  have ig := K.eval_int hv hu hv' hg hn zero_le_one (by simpa using hb)
  have iF := K.eval_int hv hh hv' hf hm (add_nonneg hd hk) (by
    filter_upwards [he,hb] with s hs hu'
    have h₁ := abs_sub_le (h s) (κ*u s) 0
    simp only [sub_zero,abs_mul,abs_of_nonneg hk] at h₁
    linarith [mul_le_mul_of_nonneg_left hu' hk])
  unfold eval
  rw [← integral_const_mul,← integral_sub iF (ig.const_mul κ)]
  have hnn := add_nonneg hd (mul_nonneg hk hr)
  refine abs_integral_le_integral_abs.trans ?_
  rw [← K.major_eq hv,← integral_const_mul]
  refine integral_mono_ae (iF.sub (ig.const_mul κ)).abs ((K.major_int hv).const_mul _) ?_
  filter_upwards [hm,herr,lift_ae K.fst hb,lift_ae K.fst he] with w hw he' hb' hl'
  rw [show f w * h (K.left w) * v (K.right w) - κ * (g w * u (K.left w) * v (K.right w))
     = (f w*h (K.left w)-κ*(g w*u (K.left w)))*v (K.right w) by ring,abs_mul]
  have h₀ := mul_le_mul_of_nonneg_right (product_error hw he' hb' hl' hk hr)
    (abs_nonneg (v (K.right w)))
  rw [mul_assoc (δ+κ*ρ)] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_left (young_abs _ _) hnn)

end
end OddSpin.Replica
