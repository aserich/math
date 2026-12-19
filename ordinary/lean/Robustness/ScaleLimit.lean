module
public import Robustness.Scale

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
open Transfer

/-- It is the tilt of each test that is scaled, not the covariance.
    It can tend to zero without weakening the moment bound. -/
theorem shrunk (a : V)
    {D J : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (G : ∀ n, Matrix (Coord V (Fin n) (D n)) (J n) ℝ)
    (R : ∀ n, Edge V → Matrix (D n) (D n) ℝ)
    (cross : ∀ᶠ n in atTop, Cross (G n) (R n))
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Close (G n) h)
    (θ : ℕ → ℝ) (hθ : ∀ᶠ n in atTop, θ n ∈ Set.Icc (0:ℝ) 1)
    {γ : ℝ} (hg : 0 < γ)
    (signal : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ Finset.univ →
      (4+γ)*log n ≤ boundary (proxy (θ n) (fun p => frob (R n p))) B) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (J n))).real
        {x | ¬Robust a (shrink (θ n) (observed (G n) (R n) x) (fun p => frob (R n p))) 1}) atTop (𝓝 0) := by
  let ε := min 1 (γ/2)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have he1 : ε ≤ 1 := min_le_left _ _
  have hγ : ε ≤ γ/2 := min_le_right _ _
  let κ := 5*ε/16
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨N,r,hN,hv,hk',hr⟩ := choose_params (Fintype.card V) he
  let M := size (Fintype.card V) r
  obtain ⟨h, hn, hu, hradius⟩ := choose_radius V M ε he
  let X := fun n x => shrink (θ n) (observed (G n) (R n) x) (fun p => frob (R n p))
  let A := fun n => proxy (θ n) (fun p => frob (R n p))
  have hm : ∀ᶠ n in atTop, Moments (stdGaussian (EuclideanSpace ℝ (J n)))
      (X n) (A n) (1-ε/16) M := by
    filter_upwards [cross, weak h hn,hθ] with n hcross hcl hq
    apply shrink_moments hq
    exact fixed_moments he he1 hcross hcl hn.le hu hradius
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := hlog.const_mul_atTop (show 0 < ε/256 by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (grid_limit N (fun n => stdGaussian (EuclideanSpace ℝ (J n)))
      X A he he1 M hm)
  filter_upwards [signal, ht.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℕ)] with n hs htol hn'
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hbad hgood
  have hl : 0 < log n := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')
  apply hbad
  refine recover a (by positivity) (by positivity) ?_ hk hk' hr hN hgood zero_le_one
    (margin he he1 hl htol rfl hv)
  intro B hb ht'
  refine le_trans ?_ (hs B hb ht')
  linarith only [mul_le_mul_of_nonneg_right hγ hl.le, mul_pos he hl]

def tilt (u a ℓ : ℝ) := 2*(1+u)*√(a*ℓ)/a

theorem tilt_spec {u a ℓ z : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hz : u ≤ z)
    (hl : 0 < ℓ) (ha : (4+12*u)*ℓ ≤ a) :
    0 < tilt u a ℓ ∧ tilt u a ℓ ≤ 1 ∧
    (4+u)*ℓ ≤ tilt u a ℓ ^ 2 * a ∧
    a/2-(1+z)*√(a*ℓ) ≤ (1-tilt u a ℓ)*a/2 := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have he : tilt u a ℓ * a = 2*(1+u)*√(a*ℓ) := div_mul_cancel₀ _ hp.ne'
  have hu2 : 4*(1+u)^2 ≤ 4+12*u := by nlinarith
  have hsq : tilt u a ℓ^2 * a = 4*(1+u)^2*ℓ := by
    apply mul_right_cancel₀ hp.ne'
    calc
      _ = (tilt u a ℓ*a)^2 := by ring
      _ = _ := by rw [he,mul_pow,Real.sq_sqrt (by positivity)];ring
  refine ⟨by unfold tilt;positivity,?_,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_right hu2 hl.le).trans ha
    have hh' : tilt u a ℓ^2 ≤ 1 := by
      exact le_of_mul_le_mul_right (by rw [hsq,one_mul]; exact hh) hp
    nlinarith
  · rw [hsq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hl.le
  · linarith only [he,mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (a*ℓ))]

/-- Every deterministic lower bound on the cut energies gives a simultaneous
    lower bound on the distance-normalized gap, including all fractional moves. -/
theorem leading (r : V)
    {D J : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (G : ∀ n, Matrix (Coord V (Fin n) (D n)) (J n) ℝ)
    (R : ∀ n, Edge V → Matrix (D n) (D n) ℝ)
    (cross : ∀ᶠ n in atTop, Cross (G n) (R n))
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Close (G n) h)
    (a : ℕ → ℝ) {ε : ℝ} (he : 0 < ε)
    (sep : ∀ᶠ n : ℕ in atTop, (4+ε)*log n ≤ a n)
    (signal : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      a n ≤ boundary (fun p => frob (R n p)) B) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (J n))).real
        {x | ¬Protected r (weight (observed (G n) (R n) x))
          (a n/2-(1+z)*√(a n*log n))}) atTop (𝓝 0) := by
  let u := min z (min 1 (ε/12))
  have hu : 0 < u := lt_min hz (lt_min zero_lt_one (by positivity))
  have hv : u ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have he' : u ≤ ε/12 := (min_le_right _ _).trans (min_le_right _ _)
  let θ := fun n : ℕ => tilt u (a n) (log n)
  have ht : ∀ᶠ n in atTop, 0 < a n ∧ 0 < θ n ∧ θ n ≤ 1 ∧
      (4+u)*log n ≤ θ n^2 * a n ∧
      a n/2-(1+z)*√(a n*log n) ≤ (1-θ n)*a n/2 := by
    filter_upwards [sep,eventually_gt_atTop (1:ℕ)] with n ha hn
    have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
    exact ⟨lt_of_lt_of_le (by positivity) ha,
      tilt_spec hu hv (min_le_left _ _) hl
        ((mul_le_mul_of_nonneg_right (by linarith only [he'] : 4+12*u ≤ 4+ε) hl.le).trans ha)⟩
  have hθ : ∀ᶠ n in atTop, θ n ∈ Set.Icc (0:ℝ) 1 :=
    ht.mono fun _ h => ⟨h.2.1.le,h.2.2.1⟩
  have hc : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (4+u)*log n ≤ boundary (proxy (θ n) (fun p => frob (R n p))) B := by
    filter_upwards [ht,signal] with n hh hs
    intro B hB hn
    rw [proxy_boundary]
    exact hh.2.2.2.1.trans (mul_le_mul_of_nonneg_left (hs B hB hn) (sq_nonneg _))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (shrunk r G R cross weak θ hθ hu hc)
  filter_upwards [signal,ht] with n hs hh
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x bad good
  exact bad (weaken (protected_of_shrink r hh.2.1 hh.2.2.1 hh.1.le hs good) hh.2.2.2.2)

end
end RowLP.Stability
