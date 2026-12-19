module

public import RowLP.Population
public import RowLP.Integer

@[expose] public section

/-! The planted matching theorem entirely in raw population coordinates.
Input to the separate finite acquisition model is taken after whitening. -/

namespace RowLP.Raw
open MultiView.Many MultiView.Many.Finite MultiView.Information RowLP.Finite
open Matrix Finset Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

section
variable {D : Type*} [Fintype D] [DecidableEq D]
theorem normalized_bound {n : ℕ} {C : Joint V D} (hc : C.PosDef) (hs : Small (normalized C) 1)
    (x : EuclideanSpace ℝ (Input V (Fin n) D))
    (hx : x.ofLp ⬝ᵥ x.ofLp ≤ (radius (Input V (Fin n) D) n:ℝ))
    (σ : Orders V (Fin n)) (r : Coord V (Fin n) D) :
    |display σ (generation (Fin n) C *ᵥ x.ofLp) r| ≤ bound V D n := by
  let Y := generation (Fin n) C *ᵥ x.ofLp
  let j : Coord V (Fin n) D := ((r.1.1,σ r.1.1 r.1.2),r.2)
  have hv : Y ⬝ᵥ Y ≤ (1+1) * (x.ofLp ⬝ᵥ x.ofLp) :=
    close_upper (close hc hs) (by norm_num) x.ofLp
  have hq : Y j * Y j ≤ Y ⬝ᵥ Y := single_le_sum
    (f := fun a => Y a * Y a) (fun a _ => mul_self_nonneg _) (mem_univ j)
  change |Y j| ≤ (bound V D n:ℝ)
  simp only [bound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Y j - 1),sq_nonneg (Y j + 1)]

end

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (a : V) (C : ∀ n, Joint V (D n))

theorem sample_success
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (normalized (C n)) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ¬Robust a (observed (generation (Fin n) (C n)) (pairs (normalized (C n))) x) 1})
      atTop (𝓝 0) := by
  let R := fun n => normalized (C n)
  have hp : ∀ᶠ n in atTop, (R n).PosDef := pop.mono fun _ h => normalized_pos h
  have hi : Sufficient R ε := by
    filter_upwards [pop, info] with n hn ht
    intro B hb hb'
    simpa only [R,normalized_cut hn] using ht B hb hb'
  apply RowLP.gaussian _ _ _ _ _ he (cut_signal R hp weak he hi)
  · filter_upwards [pop] with n hn
    exact cross hn
  · intro h hh
    filter_upwards [pop, weak h hh] with n hn hs
    exact close hn hs

/-- The raw optimizer sees displayed rows and marginal / pair covariances.
The information hypothesis uses the original determinants as well. -/
theorem ordinary_lp
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (normalized (C n)) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          ¬Wins a σ (linear (coefficients (C n)) Y)})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (sample_success a C pop weak he info)
  filter_upwards [pop] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩ hs
  apply hbad
  rw [← same_objective hn, standardize_display, ← draw_eq]
  exact RowLP.perturbed σ hs _ (fun e => by
    rw [display_eq]
    change |linear (pairs (normalized (C n))) (generation (Fin n) (C n) *ᵥ x.ofLp) (reindex σ e) -
      linear (pairs (normalized (C n))) (generation (Fin n) (C n) *ᵥ x.ofLp) (reindex σ e)| ≤ (1:ℝ)
    simp)

/-- Simultaneous raw and finite-record statements, on the same draw. -/
theorem exact_and_integer
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (normalized (C n)) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          let m := bound V (D n) n
          let z := encode m (pairs (normalized (C n))) (standardize (C n) Y)
          ¬(Wins a σ (linear (coefficients (C n)) Y) ∧
             Program.Solves a σ (rawWeight z))}) atTop (𝓝 0) := by
  have hex : Tendsto (fun n : ℕ => exp (-(1/16)*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num :
      -(1/16:ℝ) < 0))
  have ht := (sample_success a C pop weak he info).add hex
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [pop,weak 1 zero_lt_one] with n hc hs
  let J := Input V (Fin n) (D n)
  let m := bound V (D n) n
  refine le_trans ?_ (add_le_add le_rfl (tail J n))
  refine le_trans ?_ (measureReal_union_le _ _)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩
  by_cases hx : (radius J n:ℝ) < x.ofLp ⬝ᵥ x.ofLp
  · exact Or.inr hx
  left
  let Y := display σ (generation (Fin n) (C n) *ᵥ x.ofLp)
  let R := pairs (normalized (C n))
  have hr : ∀ p d e, |R p d e| ≤ (m:ℝ) := by
    intro p d e
    have hm : (2:ℝ) ≤ m := by exact_mod_cast two_le V (D n) n
    exact (covariance_bound (normalized_pos hc) hs (p.val.1,d) (p.val.2,e)).trans hm
  have hy : ∀ t, |Y t| ≤ (m:ℝ) := normalized_bound hc hs x (le_of_not_gt hx) σ
  let N := scale V (D n) m
  intro hgood
  apply hbad
  rw [← same_objective hc, standardize_display, ← draw_eq]
  constructor
  · apply RowLP.perturbed σ hgood
    intro e
    rw [display_eq]
    change |linear R (generation (Fin n) (C n) *ᵥ x.ofLp) (reindex σ e) -
      linear R (generation (Fin n) (C n) *ᵥ x.ofLp) (reindex σ e)| ≤ (1:ℝ)
    simp
  · apply RowLP.Finite.solves_of_grid
    apply RowLP.perturbed σ hgood
    intro e
    change |linear (entries m N R) (data m N Y) e - linear R Y e| ≤ 1
    exact (RowLP.Finite.grid_error _ _ hr hy e).trans (by norm_num)

end
end RowLP.Raw
