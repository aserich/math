module

public import MultiView.FiniteScores

@[expose] public section

/-!
End-to-end finite-input version for a fixed number of views. The LP
is an explicit nonnegative standard-form program with integer data.
-/

namespace MultiView.Many.Finite
open MultiView.Information MultiView.Gaussian Matrix Real Filter Topology
open ProbabilityTheory MeasureTheory
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype D]

/-- Integer input representation. Only the size, pair blocks and displayed
observations enter the program. -/
structure Records (V I D : Type*) [LinearOrder V] where
  covariance : Edge V → D → D → ℤ
  observations : Coord V I D → ℤ

def encode (m : ℕ) (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) : Records V I D :=
  ⟨fun p d e => code m (scale V D m) (R p d e), fun t => code m (scale V D m) (Y t)⟩

/-- Compute the integer objective using just the records and the public
scale. Real casts in this expression embed rational calculations. -/
def objective (m : ℕ) (z : Records V I D) (e : Tuple V I) : ℤ :=
  let N := scale V D m
  let R := fun p => Matrix.of fun d f => (z.covariance p d f:ℝ)/N
  let Y := fun t => (z.observations t:ℝ)/N
  ⌊costs R Y e + 1/2⌋

theorem objective_eq (m : ℕ) (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) :
    objective m (encode m R Y) = weights m R Y := rfl

theorem record_bounds (m : ℕ) (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) :
    let z := encode m R Y
    let u := (scale V D m:ℤ)*(m+1)
    (∀ p d e, |z.covariance p d e| ≤ u) ∧
    (∀ t, |z.observations t| ≤ u) ∧
    (∀ e, |objective m z e| ≤ (cap V D m:ℤ)) := by
  exact ⟨fun _ _ _ => code_bound m (scale_pos V D m) _,fun _ => code_bound m (scale_pos V D m) _,
    weights_bound R Y m⟩

variable {F : ℕ → Type*} [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (a : V) (C : ∀ n, Joint V (F n))

/-- The integer program data depend on the observations, not the hidden
order. The variables of the LP are unrestricted nonnegative reals. -/
theorem recovery
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (F n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          let m := bound V (F n) n
          let z := encode m (pairs (C n)) Y
          ¬Program.Solves a σ (objective m z)}) atTop (𝓝 0) := by
  have hex : Tendsto (fun n : ℕ => exp (-(1/16)*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num :
      -(1/16:ℝ) < 0))
  have ht := (Many.exact_recovery a C pop weak he info).add hex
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
  refine ⟨σ, fun e => (objective m (encode m (pairs (C n)) Y) e:ℝ),
    weights_error _ _ hr hy, ?_⟩
  exact fun hw => hbad (Program.solves_of_wins hw)

end
end MultiView.Many.Finite
