module

public import RowLP.Finite

@[expose] public section

/-! The actual integer record theorem, with ordinary LP constraints. -/

namespace RowLP.Finite
open MultiView.Many MultiView.Many.Finite MultiView.Information
open Matrix Filter Topology Real ProbabilityTheory MeasureTheory
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

variable {F : ℕ → Type*} [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (a : V) (C : ∀ n, Joint V (F n))

/-- The integer program data depend on the observations, not the hidden
order. The variables of the LP are unrestricted nonnegative reals. -/
theorem integer_recovery
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (F n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          let m := bound V (F n) n
          let z := encode m (pairs (C n)) Y
          ¬Program.Solves a σ (rawWeight z)}) atTop (𝓝 0) := by
  have hex : Tendsto (fun n : ℕ => exp (-(1/16)*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num :
      -(1/16:ℝ) < 0))
  have ht := (RowLP.robust_recovery a C pop weak he info).add hex
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [pop,weak 1 zero_lt_one] with n hc hs
  let J := Input V (Fin n) (F n)
  let μ := stdGaussian (EuclideanSpace ℝ J)
  let m := bound V (F n) n
  refine le_trans ?_ (add_le_add le_rfl (tail J n))
  refine le_trans ?_ (measureReal_union_le _ _)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩
  by_cases hx : (radius J n:ℝ) < x.ofLp ⬝ᵥ x.ofLp
  · exact Or.inr hx
  left
  let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
  have hr : ∀ p d e, |pairs (C n) p d e| ≤ (m:ℝ) := by
    intro p d e
    have hm : (2:ℝ) ≤ m := by exact_mod_cast two_le V (F n) n
    exact (covariance_bound hc hs (p.val.1,d) (p.val.2,e)).trans hm
  have hy : ∀ t, |Y t| ≤ (m:ℝ) := raw_bound hc hs x (le_of_not_gt hx) σ
  let N := scale V (F n) m
  refine ⟨σ, linear (entries m N (pairs (C n))) (data m N Y), ?_, ?_⟩
  · intro e
    exact (RowLP.Finite.grid_error _ _ hr hy e).trans (by norm_num)
  · exact fun hw => hbad (solves_of_grid _ _ hw)

end
end RowLP.Finite
