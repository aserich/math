-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactMGF
public import OAI.Probability.DilutedSpin.GlobalSelectedError

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

/-!
Direct control of both sources of score variation. The random variable
being concentrated is precisely OpenAI's fullSelectedRawScore, with the
thermal path deviation retained. All countable probe types stay present.
-/

section
variable {Ω I X Y : Type} [Fintype Ω] {A : I → Type} [∀ i, Fintype (A i)]
    {L M : ℕ}
    (T : KernelTower Ω L) (Q : (i : I) → Fin L → FiniteLaw (A i)) (m : Fin L → ℝ)
    (b : RootPath Y M → (k : ℕ) → RootPath X k → FinitePath Ω L → ℝ)
    (sel : I → Bool) (fixed D E : (i : I) → FinitePath Ω L → FinitePath (A i) L → ℝ)
    (t : ℝ)

/-- The uncorrected log partition function at the selected coordinate. -/
noncomputable def logAt (u : ℝ) (z : FullRootState Y X I M) : ℝ :=
  root T Q m (b z.1 z.2.1.1 z.2.1.2) (rootArray z.2.2.1 z.2.2.2)
    (selectedFactor sel fixed D E t u)

theorem path_bound
    (hD : ∀ i x y, |D i x y| ≤ 1) (hE : ∀ i x y, |E i x y| ≤ 1)
    {c u r : ℝ} (hc : 0 < c) (hm : ∀ i, c ≤ m i)
    (ht : |t| ≤ 1/4) (hu : |u| ≤ 1/4) (hr : 0 < r)
    (hrp : |u+r| ≤ 1/4) (hrn : |u-r| ≤ 1/4) (s B : ℝ)
    (z : FullRootState Y X I M)
    (hp : logAt T Q m b sel fixed D E t (u+r) z - logAt T Q m b sel fixed D E t u z ≤ r*s+B)
    (hn : logAt T Q m b sel fixed D E t (u-r) z - logAt T Q m b sel fixed D E t u z ≤ (-r)*s+B) :
    r * fullSelectedDeviation T Q m b sel fixed D E t z u s ≤
        B+2*(z.2.2.1:ℝ)*r^2+1/c := by
  let roots := rootArray z.2.2.1 z.2.2.2
  exact pointwise_contact (tower roots L T Q) m hc hm
    (otherLog (b z.1 z.2.1.1 z.2.1.2) roots sel fixed)
    (selectedCoefficient roots sel D) (selectedCoefficient roots sel E)
    (selectedCoefficient_bound _ sel D hD) (selectedCoefficient_bound _ sel E hE)
    ht hu hr hrp hrn s B (by rw [selected_perturbLog_eq,selected_perturbLog_eq]; exact hp)
                         (by rw [selected_perturbLog_eq,selected_perturbLog_eq]; exact hn)

theorem score_deviation (u s : ℝ) (z : FullRootState Y X I M) :
    |fullSelectedRawScore T Q m b sel fixed D E t z u - s| ≤
        fullSelectedDeviation T Q m b sel fixed D E t z u s := by
  unfold fullSelectedDeviation fullSelectedRawScore packRoot selectedScore
  dsimp only
  rw [selected_perturbLog_eq]
  have aux {W : Type} [Fintype W] (P : FiniteLaw W) (f : W → ℝ) :
      |P.expect f - s| ≤ P.expect (fun a => |f a - s|) := by
    have hu := P.expect_mono (fun a => le_abs_self (f a-s))
    have hl := P.expect_mono (fun a => neg_le_abs (f a-s))
    simp only [FiniteLaw.expect_neg,FiniteLaw.expect_sub,FiniteLaw.expect_const] at hu hl
    exact abs_le.mpr ⟨neg_le.mp hl,hu⟩
  exact aux _ _

theorem shift_deviation (u s v : ℝ) (z : FullRootState Y X I M) :
    fullSelectedDeviation T Q m b sel fixed D E t z u v ≤
        fullSelectedDeviation T Q m b sel fixed D E t z u s + |s-v| := by
  have aux {W : Type} [Fintype W] (P : FiniteLaw W) (f : W → ℝ) :
      P.expect (fun a => |f a-v|) ≤ P.expect (fun a => |f a-s|)+|s-v| := by
    have h := P.expect_mono (fun a => abs_sub_le (f a) s v)
    rwa [P.expect_add,P.expect_const] at h
  exact aux _ _
end

section
variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

/-- Recenter a nonnegative path deviation about the disorder mean
with no differentiation of that mean. -/
theorem recenter (g : Z → ℝ) (F : ℝ → Z → ℝ) (s : ℝ)
    (hi : Integrable g μ) (hj : Integrable (F s) μ)
    (hn : ∀ a z, 0 ≤ F a z) (h : ∀ z, |g z-s| ≤ F s z)
    (hs : ∀ v z, F v z ≤ F s z + |s-v|) :
    (∫ z, F (∫ a, g a ∂μ) z ∂μ) ≤ 2*(∫ z, F s z ∂μ) := by
  let v := ∫ a, g a ∂μ
  have hc : |s-v| ≤ ∫ z, F s z ∂μ := by
    have hh := abs_integral_le_integral_abs (μ := μ) (f := fun z => g z-s)
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at hh
    rw [abs_sub_comm]
    exact hh.trans (integral_mono ((hi.sub (integrable_const _)).abs) hj h)
  have he := integral_mono_of_nonneg (μ := μ) (f := F v)
    (ae_of_all _ (hn v)) (hj.add (integrable_const |s-v|)) (ae_of_all _ (hs v))
  simp only [Pi.add_apply,integral_add hj (integrable_const _),
    integral_const,probReal_univ,one_smul] at he
  change (∫ z, F v z ∂μ) ≤ _
  linarith

structure Window (X : ℝ → Z → ℝ) (u r s B e : ℝ) : Prop where
  integrable : ∀ i, |i-u| ≤ r → Integrable (X i) μ
  centered : ∀ i, |i-u| ≤ r →
    (∫ z, |X i z - ∫ w, X i w ∂μ| ∂μ) ≤ e
  up : (∫ z, X (u+r) z ∂μ) - (∫ z, X u z ∂μ) ≤ r*s+B
  down : (∫ z, X (u-r) z ∂μ) - (∫ z, X u z ∂μ) ≤ (-r)*s+B

/-- Average the two random secants using pressure control at three points. -/
theorem integrate (X : ℝ → Z → ℝ) (F G : Z → ℝ)
    {u r s B e K : ℝ} (hr : 0 < r)
    (hi : Integrable F μ) (hj : Integrable G μ) (hw : Window μ X u r s B e)
    (h : ∀ z A, X (u+r) z-X u z ≤ r*s+A → X (u-r) z-X u z ≤ (-r)*s+A →
      r*F z ≤ A+G z+K) :
    r*(∫ z, F z ∂μ) ≤ B+3*e+(∫ z, G z ∂μ)+K := by
  let av := fun i => ∫ w, X i w ∂μ
  let d := fun i z => |X i z - av i|
  have h0 : |u-u| ≤ r := by simpa using hr.le
  have hp : |u+r-u| ≤ r := by rw [add_sub_cancel_left,abs_of_pos hr]
  have hn : |u-r-u| ≤ r := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hr]
  have hi' (i : ℝ) (hai : |i-u| ≤ r) : Integrable (d i) μ :=
    ((hw.integrable i hai).sub (integrable_const _)).abs
  have h₀ := hi' _ h0
  have h₁ := hi' _ hp
  have h₂ := hi' _ hn
  have hsum : ∀ z, r*F z ≤ B+d u z+d (u+r) z+d (u-r) z+G z+K := by
    intro z
    apply h
    · have h1 : X (u+r) z - av (u+r) ≤ d (u+r) z := le_abs_self _
      have h2 : -(X u z - av u) ≤ d u z := neg_le_abs _
      have h3 : 0 ≤ d (u-r) z := abs_nonneg _
      have h4 : av (u+r) - av u ≤ _ := hw.up
      linarith
    · have h1 : X (u-r) z - av (u-r) ≤ d (u-r) z := le_abs_self _
      have h2 : -(X u z - av u) ≤ d u z := neg_le_abs _
      have h3 : 0 ≤ d (u+r) z := abs_nonneg _
      have h4 : av (u-r) - av u ≤ _ := hw.down
      linarith
  have ht := integral_mono (hi.const_mul r)
      ((((((integrable_const B).add h₀).add h₁).add h₂).add hj).add (integrable_const K)) hsum
  rw [integral_add' (((((integrable_const B).add h₀).add h₁).add h₂).add hj) (integrable_const K),
      integral_add' ((((integrable_const B).add h₀).add h₁).add h₂) hj,
      integral_add' (((integrable_const B).add h₀).add h₁) h₂,
      integral_add' ((integrable_const B).add h₀) h₁,integral_add' (integrable_const B) h₀,
      integral_const,integral_const,probReal_univ,one_smul,one_smul,integral_const_mul] at ht
  have hc (i : ℝ) (hai : |i-u| ≤ r) : (∫ z, d i z ∂μ) ≤ e := hw.centered i hai
  linarith [hc _ h0,hc _ hp,hc _ hn]

end

section
variable {Ω I X Y : Type} [Fintype Ω] {A : I → Type} [∀ i, Fintype (A i)]
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace X] [MeasurableSpace Y] {L M : ℕ}
    (ξ : Fin M → Measure Y) [∀ j, IsProbabilityMeasure (ξ j)]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure I) [IsProbabilityMeasure ν] (a v : ℝ≥0)
    (T : KernelTower Ω L) (Q : (i : I) → Fin L → FiniteLaw (A i)) (m : Fin L → ℝ)
    (b : RootPath Y M → (k : ℕ) → RootPath X k → FinitePath Ω L → ℝ)
    (sel : I → Bool) (fixed D E : (i : I) → FinitePath Ω L → FinitePath (A i) L → ℝ)
    (t : ℝ)

/-- The only pressure input is a common upper quadratic at the deterministic
contact, together with control of absolute root fluctuations. -/
theorem contact_bound
    (hb : ∀ k y, Measurable (fun z : RootPath Y M × RootPath X k => b z.1 k z.2 y))
    (hD : ∀ i x y, |D i x y| ≤ 1) (hE : ∀ i x y, |E i x y| ≤ 1)
    {c u r s B e : ℝ} (hc : 0 < c) (hm : ∀ i, c ≤ m i)
    (ht : |t| ≤ 1/4) (hu : |u| ≤ 1/4) (hr : 0 < r)
    (hrp : |u+r| ≤ 1/4) (hrn : |u-r| ≤ 1/4)
    (hw : Window (fullRootLaw ξ μ ν a v) (logAt T Q m b sel fixed D E t) u r s B e) :
    r * fullSelectedError ξ μ ν a v T Q m b sel fixed D E t u ≤
        2*(B+3*e+2*v*r^2+1/c) := by
  let P := fullRootLaw ξ μ ν a v
  let F := fun w z => fullSelectedDeviation T Q m b sel fixed D E t z u w
  let g := fun z => fullSelectedRawScore T Q m b sel fixed D E t z u
  let G := fun z : FullRootState Y X I M => 2*(z.2.2.1:ℝ)*r^2
  have hn : Integrable (fun z : FullRootState Y X I M => (z.2.2.1:ℝ)) P :=
    (fullRoot_count_memLp ξ μ ν a v).integrable (by norm_num)
  have hi : Integrable g P := by
    refine (hn.const_mul 2).mono'
      ((measurable_fullSelectedRawScore T Q m b sel fixed D E t hb).comp
       (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs]
      exact fullSelectedRawScore_bound T Q m b sel fixed D E t hD hE ht hu z)
  have hj : Integrable (F s) P := by
    refine ((hn.const_mul 2).add (integrable_const |s|)).mono'
      ((measurable_fullSelectedDeviation T Q m b sel fixed D E t hb measurable_const).comp
       (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (fullSelectedDeviation_nonneg T Q m b sel fixed D E t z u s)]
      exact fullSelectedDeviation_bound T Q m b sel fixed D E t hD hE ht hu z s)
  have hk : Integrable G P := (hn.const_mul 2).mul_const _
  have h0 := recenter P g F s hi hj
      (fun w z => fullSelectedDeviation_nonneg T Q m b sel fixed D E t z u w)
      (score_deviation T Q m b sel fixed D E t u s)
      (shift_deviation T Q m b sel fixed D E t u s)
  have h1 := integrate P _ (F s) G (K := 1/c) hr hj hk hw
      (fun z A => path_bound T Q m b sel fixed D E t hD hE hc hm ht hu hr hrp hrn s A z)
  have hv : (∫ z, G z ∂P) = 2*v*r^2 := by
    dsimp only [G,P]
    rw [integral_mul_const,integral_const_mul,fullRoot_count_mean]
  rw [hv] at h1
  change r*(∫ z, F (∫ w, g w ∂P) z ∂P) ≤ _
  linarith [mul_le_mul_of_nonneg_left h0 hr.le]

end

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
