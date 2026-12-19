module

public import OddSpin.Terminal

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# Strict comparison by likelihood ratio

We only need a strict comparison at two points of full support.
No regularity of the ratio in the tails is required.
-/

variable {μ : Measure ℝ} [μ.IsOpenPosMeasure] {f a b : ℝ → ℝ}

theorem strict_ratio
    (hf : Continuous f) (ha : Continuous a) (hb : Continuous b)
    (ia : Integrable a μ) (ib : Integrable b μ)
    (ifa : Integrable (fun x => a x*f x) μ) (ifb : Integrable (fun x => b x*f x) μ)
    (pa : 0 < ∫ x, a x ∂μ) (pb : 0 < ∫ x, b x ∂μ)
    (hm : ∀ x y, |x| ≤ |y| → f x ≤ f y ∧ a y*b x ≤ a x*b y)
    (hs : ∃ x y, f x < f y ∧ a y*b x < a x*b y) :
    (∫ x, a x*f x ∂μ)/(∫ x, a x ∂μ) < (∫ x, b x*f x ∂μ)/(∫ x, b x ∂μ) := by
  let A := ∫ x, a x ∂μ
  let B := ∫ x, b x ∂μ
  let C := ∫ x, a x*f x ∂μ
  let D := ∫ x, b x*f x ∂μ
  let F := fun y x => (b y*f y)*a x + a y*(b x*f x) - b y*(a x*f x) - (a y*f y)*b x
  let G := fun y => A*(b y*f y) + D*a y - C*b y - B*(a y*f y)
  have r (y x : ℝ) : F y x = (f y-f x)*(a x*b y-a y*b x) := by unfold F; ring
  have hn (y x : ℝ) : 0 ≤ F y x := by
    rw [r]
    rcases le_total |x| |y| with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hm _ _ h).1) (sub_nonneg.mpr (hm _ _ h).2)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm _ _ h).1)
      (sub_nonpos.mpr (hm _ _ h).2)
  have hi (y : ℝ) : Integrable (F y) μ :=
    ((((ia.const_mul _).add (ifb.const_mul _))).sub (ifa.const_mul _)).sub (ib.const_mul _)
  have he (y : ℝ) : (∫ x, F y x ∂μ) = G y := by
    unfold F
    erw [integral_sub (((ia.const_mul _).add (ifb.const_mul _)).sub (ifa.const_mul _)) (ib.const_mul _),
      integral_sub ((ia.const_mul _).add (ifb.const_mul _)) (ifa.const_mul _),
      integral_add (ia.const_mul _) (ifb.const_mul _)]
    simp only [integral_const_mul,G,A,B,C,D]; ring
  have hg : Integrable G μ :=
    (((ifb.const_mul _).add (ia.const_mul _)).sub (ib.const_mul _)).sub (ifa.const_mul _)
  obtain ⟨x,y,hx,hy⟩ := hs
  have hp : 0 < G y := by
    rw [← he y]
    exact integral_pos_of_integrable_nonneg_ne_zero (by unfold F; fun_prop) (hi y) (hn y)
      (x := x) (by rw [r];exact (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)).ne')
  have hpos : 0 < ∫ y, G y ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (by unfold G; fun_prop) hg
      (fun z => (he z) ▸ integral_nonneg (hn z)) hp.ne'
  unfold G at hpos
  erw [integral_sub (((ifb.const_mul _).add (ia.const_mul _)).sub (ib.const_mul _))
    (ifa.const_mul _),integral_sub ((ifb.const_mul _).add (ia.const_mul _)) (ib.const_mul _),
    integral_add (ifb.const_mul _) (ia.const_mul _)] at hpos
  simp only [integral_const_mul,A,B,C,D] at hpos
  rw [div_lt_div_iff₀ pa pb]
  linarith

end
end OddSpin.Heat
