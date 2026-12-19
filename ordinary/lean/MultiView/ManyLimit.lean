module

public import MultiView.ManyBlocks

@[expose] public section

/-! The high probability conclusion in cut-energy units. -/

namespace MultiView.Many
open MultiView.Gaussian Matrix Real MeasureTheory ProbabilityTheory
open Filter Topology
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The weak covariance limit gives an admissible radius for every fixed
neighborhood size. The required radius can be extremely small. -/
theorem choose_radius (V : Type*) [Fintype V] [LinearOrder V] (M : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ε/128 ∧
      2*(1-ε/16)*((Fintype.card (Edge V):ℝ)*(M:ℝ)^2)*h*(1+ε/128) ≤ (ε/128)/4 := by
  let η := ε/128
  let Q := (Fintype.card (Edge V):ℝ)*(M:ℝ)^2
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
    {G : Matrix (Coord V I D) K ℝ} {R : Edge V → Matrix D D ℝ}
    {h ε : ℝ} {M : ℕ}
    (he : 0 < ε) (he1 : ε ≤ 1) (cross : Cross G R) (cl : Close G h)
    (hn : 0 ≤ h) (hu : h ≤ ε/128)
    (hr : 2*(1-ε/16)*((Fintype.card (Edge V):ℝ)*(M:ℝ)^2)*h*(1+ε/128) ≤ (ε/128)/4) :
    Moments (stdGaussian (EuclideanSpace ℝ K)) (observed G R)
      (fun p => frob (R p)) (1-ε/16) M := by
  have cov : Upper G (1+ε/128) := by
    intro x
    exact (close_upper cl hn x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (self_nonneg x))
  exact (frame cross).moments hn (by linarith) (by linarith) (by linarith)
    (tilt_rate he) cov (atom_small cross cl hn) hr

/-- Recovery for a fixed, finite set of views. The cut-energy margin is
uniform across cuts, even when their energies are of different orders. -/
theorem gaussian (a : V)
    {D K : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (G : ∀ n, Matrix (Coord V (Fin n) (D n)) (K n) ℝ)
    (R : ∀ n, Edge V → Matrix (D n) (D n) ℝ)
    (cross : ∀ᶠ n in atTop, Cross (G n) (R n))
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Close (G n) h)
    {γ : ℝ} (hg : 0 < γ)
    (signal : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ Finset.univ →
      (4+γ)*log n ≤ boundary (fun p => frob (R n p)) B) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (K n))).real
        {x | ¬Stable a (transformed (observed (G n) (R n) x)
          (fun p => frob (R n p))) 1}) atTop (𝓝 0) := by
  let ε := min 1 (γ/2)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have he1 : ε ≤ 1 := min_le_left _ _
  have hγ : ε ≤ γ/2 := min_le_right _ _
  obtain ⟨r, hr⟩ := exists_nat_gt (16/ε)
  have hrr : 16 ≤ (r:ℝ)*ε := ((div_lt_iff₀ he).mp hr).le
  let M : ℕ := (Fintype.card V+1)^r
  obtain ⟨h, hn, hu, hradius⟩ := choose_radius V M ε he
  have hm : ∀ᶠ n in atTop, Moments (stdGaussian (EuclideanSpace ℝ (K n)))
      (observed (G n) (R n)) (fun p => frob (R n p)) (1-ε/16) M := by
    filter_upwards [cross, weak h hn] with n hcross hcl
    exact fixed_moments he he1 hcross hcl hn.le hu hradius
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := hlog.const_mul_atTop (show 0 < ε/16 by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (good_limit (fun n => stdGaussian (EuclideanSpace ℝ (K n)))
      (fun n => observed (G n) (R n)) (fun n p => frob (R n p)) he he1 M hm)
  filter_upwards [signal, ht.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℕ)] with n hs htol hn'
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hbad hgood
  have hl : 0 < log n := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')
  apply hbad
  apply recover a he he1 hl hrr _ hgood htol
  intro B hb hn
  refine le_trans ?_ (hs B hb hn)
  linarith only [mul_le_mul_of_nonneg_right hγ hl.le, mul_pos he hl]

end
end MultiView.Many
