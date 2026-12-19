module

public import RowLP.Tails
public import MultiView.ManyLimit

@[expose] public section

/-!
Choose the grid and the number of rounds at a fixed positive signal
margin. Only after these choices is the covariance bound invoked.
-/

namespace RowLP
open Transfer
open MultiView.Many MultiView.Gaussian Matrix Real MeasureTheory ProbabilityTheory
open Filter Topology
noncomputable section

theorem choose_params (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N r : ℕ, 0 < N ∧ 1/(N:ℝ) ≤ ε/128 ∧ 0 < r ∧ (colors K:ℝ)/r ≤ 5*ε/16 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(ε/128))
  obtain ⟨r,hr⟩ := exists_nat_gt ((colors K:ℝ)/(5*ε/16))
  have hp : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have hpr : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) hr
  refine ⟨N,r,by exact_mod_cast hp,(div_le_iff₀ hp).mpr ?_,by exact_mod_cast hpr,
    (div_le_iff₀ hpr).mpr ?_⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hN).le
  · rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hr).le

theorem margin {ε ℓ η κ v : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hl : 0 < ℓ) (ht : η ≤ ε/256*ℓ)
    (hk : κ = 5*ε/16) (hv : v ≤ ε/128) :
    κ*((1+ε/8)*ℓ) + v*((1+ε/8)*ℓ) + 2*η < 3*ε/8*ℓ := by
  subst κ
  have h : (1+ε/8)*ℓ ≤ (9/8)*ℓ := by linarith only [hl,mul_le_mul_of_nonneg_right he' hl.le]
  have h1 := mul_le_mul_of_nonneg_right hv (show 0 ≤ (1+ε/8)*ℓ by positivity)
  linarith only [ht,h1,mul_le_mul_of_nonneg_left h he.le,mul_pos he hl]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- All fractional competitors under the row constraints, with the
unmodified pair scores. The latent dimension may be arbitrary. -/
theorem gaussian (a : V)
    {D J : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (G : ∀ n, Matrix (Coord V (Fin n) (D n)) (J n) ℝ)
    (R : ∀ n, Edge V → Matrix (D n) (D n) ℝ)
    (cross : ∀ᶠ n in atTop, Cross (G n) (R n))
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Close (G n) h)
    {γ : ℝ} (hg : 0 < γ)
    (signal : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ Finset.univ →
      (4+γ)*log n ≤ boundary (fun p => frob (R n p)) B) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (J n))).real
        {x | ¬Robust a (observed (G n) (R n) x) 1}) atTop (𝓝 0) := by
  let ε := min 1 (γ/2)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have he1 : ε ≤ 1 := min_le_left _ _
  have hγ : ε ≤ γ/2 := min_le_right _ _
  let κ := 5*ε/16
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨N,r,hN,hv,hk',hr⟩ := choose_params (Fintype.card V) he
  let M := size (Fintype.card V) r
  obtain ⟨h, hn, hu, hradius⟩ := choose_radius V M ε he
  have hm : ∀ᶠ n in atTop, Moments (stdGaussian (EuclideanSpace ℝ (J n)))
      (observed (G n) (R n)) (fun p => frob (R n p)) (1-ε/16) M := by
    filter_upwards [cross, weak h hn] with n hcross hcl
    exact fixed_moments he he1 hcross hcl hn.le hu hradius
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := hlog.const_mul_atTop (show 0 < ε/256 by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (grid_limit N (fun n => stdGaussian (EuclideanSpace ℝ (J n)))
      (fun n => observed (G n) (R n)) (fun n p => frob (R n p)) he he1 M hm)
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

end
end RowLP
