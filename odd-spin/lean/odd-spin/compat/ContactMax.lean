-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactRoot

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

/-!
A one-coordinate maximum is enough. Its pressure value is compared
against a quadratic with no reference to gradients of the pressure.
-/

noncomputable def fee (a b h x : ℝ) : ℝ := (4*h/(b-a))*(x-(a+b)/2)^2

section
variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)

structure AtMaximum (X : ℝ → Z → ℝ) (u a b h e : ℝ) : Prop where
  mem : u ∈ Icc a b
  integrable : ∀ i ∈ Icc a b, Integrable (X i) μ
  centered : ∀ i ∈ Icc a b, (∫ z, |X i z - ∫ w, X i w ∂μ| ∂μ) ≤ e
  slope : ∀ i ∈ Icc a b, (∫ z, X u z ∂μ) - (∫ z, X i z ∂μ) ≤ 2*h*|i-u|
  contact : ∀ i ∈ Icc a b,
    (∫ z, X i z ∂μ) - fee a b h i ≤ (∫ z, X u z ∂μ) - fee a b h u

theorem interior {X : ℝ → Z → ℝ} {a b h u e : ℝ}
    (hab : a < b) (hh : 0 < h) (hm : AtMaximum μ X u a b h e) :
    a + (b-a)/4 ≤ u ∧ u ≤ b - (b-a)/4 := by
  let l := a+(b-a)/4
  let v := b-(b-a)/4
  have hp : 0 < 4*h/(b-a) := div_pos (by positivity) (sub_pos.mpr hab)
  have hlo : l ∈ Icc a b := by dsimp [l]; constructor <;> linarith
  have hhi : v ∈ Icc a b := by dsimp [v]; constructor <;> linarith
  constructor
  · by_contra! hn
    have hu : u < l := hn
    have hs := hm.slope _ hlo
    rw [abs_of_pos (sub_pos.mpr hu)] at hs
    have hi : fee a b h u - fee a b h l - 2*h*(l-u) = (4*h/(b-a))*(l-u)^2 := by
      dsimp [fee,l]
      field_simp [(sub_pos.mpr hab).ne']
      ring
    linarith [hm.contact _ hlo,mul_pos hp (sq_pos_of_pos (sub_pos.mpr hu))]
  · by_contra! hn
    have hu : v < u := hn
    have hs := hm.slope _ hhi
    rw [abs_of_neg (sub_neg.mpr hu)] at hs
    have hi : fee a b h u - fee a b h v - 2*h*(u-v) = (4*h/(b-a))*(u-v)^2 := by
      dsimp [fee,v]
      field_simp [(sub_pos.mpr hab).ne']
      ring
    linarith [hm.contact _ hhi,mul_pos hp (sq_pos_of_pos (sub_pos.mpr hu))]

theorem at_window [IsProbabilityMeasure μ] {X : ℝ → Z → ℝ} {a b h u e r : ℝ}
    (hab : a < b) (hh : 0 < h) (hm : AtMaximum μ X u a b h e)
    (hr : 0 < r) (hr' : r ≤ (b-a)/4) :
    u+r ∈ Icc a b ∧ u-r ∈ Icc a b ∧
    Window μ X u r (2*(4*h/(b-a))*(u-(a+b)/2)) (4*h/(b-a)*r^2) e := by
  obtain ⟨hl,hu⟩ := interior μ hab hh hm
  have he (v : ℝ) (hv : |v-u| ≤ r) : v ∈ Icc a b := by
    obtain ⟨h0,h1⟩ := abs_le.mp hv
    constructor <;> linarith
  have hp : u+r ∈ Icc a b := by constructor <;> linarith
  have hn : u-r ∈ Icc a b := by constructor <;> linarith
  refine ⟨hp,hn,fun v hv => hm.integrable v (he _ hv),
    fun v hv => hm.centered v (he _ hv),?_,?_⟩
  · have H := hm.contact _ hp
    unfold fee at H
    linarith
  · have H := hm.contact _ hn
    unfold fee at H
    linarith
end

theorem normalize {w x y c d K : ℝ}
    (hx : 1 ≤ x) (hw : 0 < w) (hc : 0 < c)
    (h : x^(-(1:ℝ)/8)*y ≤ 2*(4*(w*x^((3:ℝ)/4))/d * (x^(-(1:ℝ)/8))^2 +
      3*(K*Real.sqrt x)+2*(x^((3:ℝ)/4))*(x^(-(1:ℝ)/8))^2 + 1/c)) :
    y/(w*x^((3:ℝ)/4)) ≤ 2*(4*w/d+3*K+2+1/c)/w * x^(-(1:ℝ)/8) := by
  let r := x^(-(1:ℝ)/8)
  let S := x^((3:ℝ)/4)
  have hx' : 0 < x := by linarith
  have hp : 0 < r := Real.rpow_pos_of_pos hx' _
  have hs : 0 < S := Real.rpow_pos_of_pos hx' _
  have hr : r^2*S = Real.sqrt x := by
    dsimp [r,S]
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx',Real.sqrt_eq_rpow]
    norm_num
  have h1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1/c by positivity)
  change r*y ≤ 2*(4*(w*S)/d * r^2 + 3*(K*Real.sqrt x)+2*S*r^2 + 1/c) at h
  change y/(w*S) ≤ 2*(4*w/d+3*K+2+1/c)/w * r
  rw [div_le_iff₀ (by positivity : 0 < w*S)]
  apply (mul_le_mul_iff_right₀ hp).mp
  have he : r*(2*(4*w/d+3*K+2+1/c)/w * r * (w*S)) =
      2*(4*(w*S)/d*r^2+3*(K*Real.sqrt x)+2*S*r^2+1/c*Real.sqrt x) := by
    rw [← hr]
    field_simp
  rw [he]
  linarith

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
