-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactTheorem

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false


/-!
Transfer to a deleted-clause reservoir. It suffices that the difference
between two expected pressures is O(√N) uniformly over the probe amplitudes.
This also covers bounded errors from discretizing a finite model.
-/

def AlmostMax (M : Family) (L N : ℕ) (u : Kind L → ℝ) (D : ℝ) : Prop :=
  u ∈ Box L ∧ ∀ v ∈ Box L, pressure M L N v - penalty L N v ≤
    pressure M L N u - penalty L N u + D * Real.sqrt N

lemma close_pressures (A M : Family) (L N : ℕ) {u : Kind L → ℝ} {D : ℝ}
    (hu : Maximizes A L N u)
    (hd : ∀ v ∈ Box L, |pressure A L N v - pressure M L N v| ≤ D * Real.sqrt N) :
    AlmostMax M L N u (2*D) := by
  refine ⟨hu.1,fun v hv => ?_⟩
  have hc : pressure A L N v - penalty L N v ≤ pressure A L N u - penalty L N u := hu.2 hv
  linarith [(abs_le.mp (hd v hv)).1,(abs_le.mp (hd u hu.1)).2]

section
variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)

structure Approx (X : ℝ → Z → ℝ) (u a b h e δ : ℝ) : Prop where
  mem : u ∈ Icc a b
  integrable : ∀ i ∈ Icc a b, Integrable (X i) μ
  centered : ∀ i ∈ Icc a b, (∫ z, |X i z - ∫ w, X i w ∂μ| ∂μ) ≤ e
  slope : ∀ i ∈ Icc a b, (∫ z, X u z ∂μ) - (∫ z, X i z ∂μ) ≤ 2*h*|i-u|
  contact : ∀ i ∈ Icc a b,
    (∫ z, X i z ∂μ) - fee a b h i ≤ (∫ z, X u z ∂μ) - fee a b h u + δ

theorem room {X : ℝ → Z → ℝ} {a b h u e δ : ℝ}
    (hab : a < b) (hh : 0 < h) (hd : δ ≤ h*(b-a)/16) (hm : Approx μ X u a b h e δ) :
    a + (b-a)/8 ≤ u ∧ u ≤ b - (b-a)/8 := by
  let l := a+(b-a)/4
  let v := b-(b-a)/4
  have hp : 0 < 4*h/(b-a) := div_pos (by positivity) (sub_pos.mpr hab)
  have hlo : l ∈ Icc a b := by dsimp [l]; constructor <;> linarith
  have hhi : v ∈ Icc a b := by dsimp [v]; constructor <;> linarith
  have hn {w : ℝ} (hw : (b-a)/8 < w) : δ < (4*h/(b-a))*w^2 := by
    refine hd.trans_lt ?_
    have he : h*(b-a)/16 = (4*h/(b-a))*((b-a)/8)^2 := by
      field_simp [(sub_pos.mpr hab).ne']
      ring
    rw [he]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw (by linarith) (by decide)) hp
  constructor
  · by_contra! hk
    have hu : (b-a)/8 < l-u := by unfold l; linarith
    have hs := hm.slope _ hlo
    rw [abs_of_pos (by linarith : 0 < l-u)] at hs
    have hi : fee a b h u - fee a b h l - 2*h*(l-u) = (4*h/(b-a))*(l-u)^2 := by
      dsimp [fee,l]
      field_simp [(sub_pos.mpr hab).ne']
      ring
    linarith [hm.contact _ hlo, hn hu]
  · by_contra! hk
    have hu : (b-a)/8 < u-v := by unfold v; linarith
    have hs := hm.slope _ hhi
    rw [abs_of_neg (by linarith : v-u < 0)] at hs
    have hi : fee a b h u - fee a b h v - 2*h*(u-v) = (4*h/(b-a))*(u-v)^2 := by
      dsimp [fee,v]
      field_simp [(sub_pos.mpr hab).ne']
      ring
    linarith [hm.contact _ hhi,hn hu]

theorem near_window {X : ℝ → Z → ℝ} {a b h u e r δ : ℝ}
    (hab : a < b) (hh : 0 < h) (hd : δ ≤ h*(b-a)/16) (hm : Approx μ X u a b h e δ)
    (hr : 0 < r) (hr' : r ≤ (b-a)/8) :
    u+r ∈ Icc a b ∧ u-r ∈ Icc a b ∧
    Window μ X u r (2*(4*h/(b-a))*(u-(a+b)/2)) (4*h/(b-a)*r^2+δ) e := by
  obtain ⟨hl,hu⟩ := room μ hab hh hd hm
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

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
