module

public import MultiView.Blocks

@[expose] public section

/-!
Exact recovery in the three-view, known Gaussian covariance model. We
state the signal margin in terms of the three squared Frobenius energies.
The labels describe the distribution and the event of successful recovery,
never additional constraints supplied to the matching algorithm.
-/

namespace MultiView.Blocks
open MultiView.Three MultiView.Gaussian Matrix Real MeasureTheory ProbabilityTheory
open Filter Topology
noncomputable section

/-- The weak covariance limit gives an admissible radius for every fixed
neighborhood size. The required radius can be extremely small. -/
theorem choose_radius (M : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ε/128 ∧
      2*(1-ε/16)*(3*(M:ℝ)^2)*h*(1+ε/128) ≤ (ε/128)/4 := by
  let η := ε/128
  let Q := 3*(M:ℝ)^2
  have hη : 0 < η := by unfold η; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let h := η/(8*(Q+1)*(1+η))
  have hp : 0 < h := by unfold h; positivity
  refine ⟨h, hp, ?_, ?_⟩
  · refine div_le_self hη.le ?_
    nlinarith [mul_nonneg hQ hη.le]
  · calc
      _ ≤ 2*1*(Q+1)*h*(1+η) := by
        change 2*(1-ε/16)*Q*h*(1+η) ≤ _
        gcongr <;> linarith
      _ = η/4 := by unfold h; field_simp; ring

/-- The law permits arbitrary finite latent dimension K and common observed
dimension D. G acts on standard independent normals. Every cross-block is
known and all off-object cross-blocks vanish. -/
theorem fixed_moments {I D K : Type*}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K]
    {G : Matrix (Coord I D) K ℝ} {R : Fin 3 → Matrix D D ℝ}
    {h ε : ℝ} {M : ℕ}
    (he : 0 < ε) (he1 : ε ≤ 1) (cross : Cross G R) (cl : Close G h)
    (hn : 0 ≤ h) (hu : h ≤ ε/128)
    (hr : 2*(1-ε/16)*(3*(M:ℝ)^2)*h*(1+ε/128) ≤ (ε/128)/4) :
    Moments (stdGaussian (EuclideanSpace ℝ K)) (observed G R)
      (frob (R 0)) (frob (R 1)) (frob (R 2)) (1-ε/16) M := by
  have cov : Upper G (1+ε/128) := by
    intro x
    exact (close_upper cl hn x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (self_nonneg x))
  exact (frame cross).moments hn (by linarith) (by linarith) (by linarith)
    (tilt_rate he) cov (atom_small cross cl hn) hr

/-- All three cut energies above 4 log n with any fixed positive margin,
in the weak-correlation regime, imply vanishing probability that a
fractional or integral competitor ties or beats the true plan. -/
theorem gaussian_three_stable
    {D K : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (G : ∀ n, Matrix (Coord (Fin n) (D n)) (K n) ℝ)
    (R : ∀ n, Fin 3 → Matrix (D n) (D n) ℝ)
    (cross : ∀ᶠ n in atTop, Cross (G n) (R n))
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Close (G n) h)
    {γ : ℝ} (hg : 0 < γ)
    (η : ℕ → ℝ)
    (tol : ∀ᶠ n : ℕ in atTop, η n ≤ min 1 (γ/2) / 16 * log n)
    (signal : ∀ᶠ n : ℕ in atTop,
      (4+γ)*log n ≤ frob (R n 0) + frob (R n 1) ∧
      (4+γ)*log n ≤ frob (R n 0) + frob (R n 2) ∧
      (4+γ)*log n ≤ frob (R n 1) + frob (R n 2)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (K n))).real
        {x | ¬Stable (transformed (observed (G n) (R n) x)
          (frob (R n 0)) (frob (R n 1)) (frob (R n 2))) (η n)}) atTop (𝓝 0) := by
  let ε := min 1 (γ/2)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have he1 : ε ≤ 1 := min_le_left _ _
  have hγ : ε ≤ γ/2 := min_le_right _ _
  obtain ⟨r, hr⟩ := exists_nat_gt (16/ε)
  have hrr : 16 ≤ (r : ℝ)*ε := ((div_lt_iff₀ he).mp hr).le
  let M : ℕ := 3^(r+1)
  obtain ⟨h, hn, hu, hradius⟩ := choose_radius M ε he
  apply stable_failure_tendsto (fun n => stdGaussian (EuclideanSpace ℝ (K n)))
    (fun n => observed (G n) (R n)) (fun n => frob (R n 0))
    (fun n => frob (R n 1)) (fun n => frob (R n 2)) he he1 hrr η tol
  filter_upwards [cross, weak h hn, signal, eventually_gt_atTop (1 : ℕ)] with n hcross hcl hs hn'
  have hlog : 0 ≤ log n := (log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')).le
  have le : (4+3*ε/2)*log n ≤ (4+γ)*log n :=
    mul_le_mul_of_nonneg_right (by linarith) hlog
  exact ⟨le.trans hs.1, le.trans hs.2.1, le.trans hs.2.2,
    fixed_moments he he1 hcross hcl hn.le hu hradius⟩

/-- All three cut energies above 4 log n with any fixed positive margin,
in the weak-correlation regime, imply vanishing probability that a
fractional or integral competitor ties or beats the true plan. -/
theorem gaussian_three
    {D K : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (G : ∀ n, Matrix (Coord (Fin n) (D n)) (K n) ℝ)
    (R : ∀ n, Fin 3 → Matrix (D n) (D n) ℝ)
    (cross : ∀ᶠ n in atTop, Cross (G n) (R n))
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Close (G n) h)
    {γ : ℝ} (hg : 0 < γ)
    (signal : ∀ᶠ n : ℕ in atTop,
      (4+γ)*log n ≤ frob (R n 0) + frob (R n 1) ∧
      (4+γ)*log n ≤ frob (R n 0) + frob (R n 2) ∧
      (4+γ)*log n ≤ frob (R n 1) + frob (R n 2)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (K n))).real
        {x | ¬Recovers (transformed (observed (G n) (R n) x)
          (frob (R n 0)) (frob (R n 1)) (frob (R n 2)))}) atTop (𝓝 0) := by
  have htol : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ min 1 (γ/2) / 16 * log n := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    exact mul_nonneg (by positivity) (log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)).le
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (gaussian_three_stable G R cross weak hg (fun _ => 0) htol signal)
  refine Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)
  intro x hbad hs
  exact hbad (hs.exact le_rfl)

end
end MultiView.Blocks
