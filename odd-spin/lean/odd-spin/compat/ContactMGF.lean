-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import OAI.Probability.DilutedSpin.FullSelectedError

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

/-!
A two-displacement estimate for the actual score of a finite hierarchy.
The proof bounds thermal and disorder fluctuation together. There is
no interchange of a second derivative with a disorder integral.
-/

section
variable {Ω : Type} [Fintype Ω] {c : ℝ}

/-- The exponential moment on a single level is bounded by the power mean
when the test exponent is no larger than the level exponent. -/
theorem one_level (P : FiniteLaw Ω) (f : Ω → ℝ)
    {m : ℝ} (hc : 0 < c) (h : c ≤ m) :
    P.expect (fun a => Real.exp (c*f a)) ≤ Real.exp (c*P.logMean m f) := by
  let b := P.logMean m f
  have hm := hc.trans_le h
  have eq : P.expect (fun a => Real.exp (m*(f a-b))) = 1 := by
    have e : m*b = Real.log (P.expMoment m f) := by
      dsimp [b, FiniteLaw.logMean]
      field_simp
    simp only [mul_sub,e,Real.exp_sub,FiniteLaw.expect_div,Real.exp_log (P.expMoment_pos m f)]
    exact div_self (P.expMoment_pos m f).ne'
  let r := c/m
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_iff₀ hm).mpr (by simpa))
  have hs (a : Ω) : Real.exp (c*(f a-b)) ≤ r * Real.exp (m*(f a-b)) + (1-r) := by
    have he := convexOn_exp.2 (mem_univ (m*(f a-b))) (mem_univ 0) hr hr' (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
        Real.exp_zero,mul_one] at he
    rwa [show c*(f a-b) = r*(m*(f a-b)) by dsimp [r]; field_simp]
  have hw := P.expect_mono hs
  rw [P.expect_add, P.expect_mul_left, eq, P.expect_const] at hw
  simp only [mul_sub, Real.exp_sub, P.expect_div] at hw
  exact (div_le_one (Real.exp_pos _)).mp (hw.trans (by linarith))

theorem moments (L : ℕ) (T : KernelTower Ω L) (m : Fin L → ℝ) (hc : 0 < c)
    (hm : ∀ i, c ≤ m i) (f : FinitePath Ω L → ℝ) :
    (law L T).expect (fun a => Real.exp (c*f a)) ≤ Real.exp (c*backwardLog L T m f) := by
  induction L with
  | zero => simp [backwardLog]
  | succ L ih =>
    rw [law_succ_expect,backwardLog]
    apply le_trans _ (one_level T.1 _ hc (hm 0))
    exact T.1.expect_mono fun x =>
      ih (T.2 x) (fun j => m j.succ) (fun j => hm j.succ) (fun y => f (x,y))

/-- Change from the unperturbed tilted tower to the shifted pressure.
The difference of the two log weights can be arbitrarily inhomogeneous. -/
theorem insertion_mgf (L : ℕ) (T : KernelTower Ω L) (m : Fin L → ℝ)
    (hc : 0 < c) (hm : ∀ i, c ≤ m i)
    (f g H : FinitePath Ω L → ℝ) (b : ℝ)
    (h : ∀ i, H i ≤ g i - f i + b) :
    (law L (tilt L T m f)).expect (fun a => Real.exp (c*H a)) ≤
       Real.exp (c*(backwardLog L T m g-backwardLog L T m f+b)) := by
  let d := fun i => g i - f i
  have he := insertion L T m f d
  rw [show (fun x => f x + d x) = g by funext x; dsimp [d]; ring] at he
  apply le_trans ((law L (tilt L T m f)).expect_mono
    (fun a => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h a) hc.le)))
  rw [he,← backwardLog_add L (tilt L T m f) m (fun i => (hc.trans_le (hm i)).ne') d b]
  exact moments L _ m hc hm (fun i => d i + b)

/-- Two signs of an exponential tilt bound the mean absolute deviation. -/
theorem two_signs (P : FiniteLaw Ω) (D : Ω → ℝ)
    {r : ℝ} (hc : 0 < c) (s A : ℝ)
    (hp : P.expect (fun a => Real.exp (c*(r*(D a-s)-A))) ≤ 1)
    (hn : P.expect (fun a => Real.exp (c*((-r)*(D a-s)-A))) ≤ 1) :
    r * P.expect (fun a => |D a-s|) ≤ A+1/c := by
  have hs (a : Ω) : c*(r*|D a-s|-A)+1 ≤
       Real.exp (c*(r*(D a-s)-A)) + Real.exp (c*((-r)*(D a-s)-A)) := by
    refine le_trans (Real.add_one_le_exp _) ?_
    rcases le_total 0 (D a-s) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h,mul_neg,neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hw := P.expect_mono hs
  rw [P.expect_add, P.expect_const, P.expect_mul_left, P.expect_sub, P.expect_const,
      P.expect_mul_left, P.expect_add] at hw
  rw [← sub_le_iff_le_add', le_div_iff₀ hc]
  linarith

/-- Semiconvexity on one path. Specialize the corrected log result to
a depth-zero hierarchy, so its score is the unsmoothed path score. -/
theorem terminal_tangent {L n : ℕ} (f : FinitePath Ω L → ℝ)
    (D E : Fin n → FinitePath Ω L → ℝ)
    (hD : ∀ q y, |D q y| ≤ 1) (hE : ∀ q y, |E q y| ≤ 1)
    {t u v : ℝ} (ht : |t| ≤ 1/4) (hu : |u| ≤ 1/4) (hv : |v| ≤ 1/4)
    (a : FinitePath Ω L) :
    (v-u)*perturbScore D E t u a ≤ perturbLog f D E t v a - perturbLog f D E t u a +
       2*(n:ℝ)*(v-u)^2 := by
  let T : KernelTower Ω 0 := ()
  let b : FinitePath Ω 0 → ℝ := fun _ => f a
  let d : Fin n → FinitePath Ω 0 → ℝ := fun q _ => D q a
  let e : Fin n → FinitePath Ω 0 → ℝ := fun q _ => E q a
  have hm : ∀ i : Fin 0, 0 < (Fin.elim0 i : ℝ) := fun i => i.elim0
  have hcv := correctedPerturbLog_convex T Fin.elim0 hm b d e
      (fun q _ => hD q a) (fun q _ => hE q a) ht
  have hd := hasDerivAt_correctedPerturbLog T Fin.elim0 (fun i => (hm i).ne') b d e t u
      (fun q _ => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
        (perturb_factor_lower D E hD hE ht hu q a))
  have hi {x : ℝ} (hx : |x| ≤ 1/4) : x ∈ Icc (-(1:ℝ)/4) (1/4) :=
     ⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩
  have htang : (v-u)*correctedPerturbScore T Fin.elim0 b d e t u ≤
       correctedPerturbLog T Fin.elim0 b d e t v - correctedPerturbLog T Fin.elim0 b d e t u := by
    rcases lt_trichotomy u v with h | h | h
    · have hq := hcv.le_slope_of_hasDerivAt (hi hu) (hi hv) h hd
      rw [slope_def_field] at hq
      simpa only [mul_comm] using (le_div_iff₀ (sub_pos.mpr h)).mp hq
    · simp [h]
    · have hq := hcv.slope_le_of_hasDerivAt (hi hv) (hi hu) h hd
      rw [slope_def_field] at hq
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hq]
  simp only [correctedPerturbLog, correctedPerturbScore, law_zero_expect,backwardLog] at htang
  change (v-u)*(perturbScore D E t u a + 4*(n:ℝ)*u) ≤
    perturbLog f D E t v a + 2*(n:ℝ)*v^2 - (perturbLog f D E t u a + 2*(n:ℝ)*u^2) at htang
  linarith

theorem pointwise_contact {L n : ℕ} (T : KernelTower Ω L) (m : Fin L → ℝ)
    (hc : 0 < c) (hm : ∀ i, c ≤ m i)
    (f : FinitePath Ω L → ℝ) (D E : Fin n → FinitePath Ω L → ℝ)
    (hD : ∀ q y, |D q y| ≤ 1) (hE : ∀ q y, |E q y| ≤ 1)
    {t u r : ℝ} (ht : |t| ≤ 1/4) (hu : |u| ≤ 1/4) (_hr : 0 < r)
    (hrp : |u+r| ≤ 1/4) (hrn : |u-r| ≤ 1/4) (s A : ℝ)
    (hp : backwardLog L T m (perturbLog f D E t (u+r)) -
          backwardLog L T m (perturbLog f D E t u) ≤ r*s + A)
    (hn : backwardLog L T m (perturbLog f D E t (u-r)) -
          backwardLog L T m (perturbLog f D E t u) ≤ (-r)*s + A) :
    r*(law L (tilt L T m (perturbLog f D E t u))).expect
         (fun a => |perturbScore D E t u a-s|) ≤ A+2*(n:ℝ)*r^2+1/c := by
  apply two_signs _ _ hc
  · apply (insertion_mgf L T m hc hm _ (perturbLog f D E t (u+r)) _ (-r*s-A)
        (fun a => by linarith [terminal_tangent f D E hD hE ht hu hrp a])).trans
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith))
  · apply (insertion_mgf L T m hc hm _ (perturbLog f D E t (u-r)) _ (r*s-A)
        (fun a => by linarith [terminal_tangent f D E hD hE ht hu hrn a])).trans
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith))

end

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
