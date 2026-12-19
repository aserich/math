module

public import RowLP.Heterogeneous

@[expose] public section

/-! Reviewer-facing version. The feasible set, the unaltered score,
the true array and strict comparison are written out below. -/

namespace RowLP.Statement
open MultiView.Many MultiView.Information Matrix Finset Filter Topology
open ProbabilityTheory MeasureTheory
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]

/-- The entire feasible set. -/
def admissible (z : (V → I) → ℝ) : Prop :=
  (∀ e, 0 ≤ z e) ∧ ∀ a i, (∑ e, if e a = i then z e else 0) = 1

/-- Each permutation sends a displayed row to its original object. -/
def planted (r : V) (σ : V → Equiv.Perm I) (e : V → I) : ℝ :=
  if ∀ a, σ a (e a) = σ r (e r) then 1 else 0

/-- Original coordinates with inverse marginal covariances.
Only C and the displayed observations are used to score a candidate. -/
def score (C : Matrix (V × D) (V × D) ℝ) (Y : (V × I) × D → ℝ) (e : V → I) :=
  ∑ p : {p : V × V // p.1 < p.2},
    let a := p.val.1
    let b := p.val.2
    let S := fun a b => C.submatrix (Prod.mk a) (Prod.mk b)
    let y := fun a d => Y ((a,e a),d)
    y a ⬝ᵥ (((S a a)⁻¹ * S a b * (S b b)⁻¹) *ᵥ y b)

theorem literal (r : V) (σ : V → Equiv.Perm I)
    (C : Matrix (V × D) (V × D) ℝ) (Y : (V × I) × D → ℝ) :
    Wins r σ (linear (Raw.coefficients C) Y) ↔
      admissible (planted r σ) ∧ ∀ z, admissible z → z ≠ planted r σ →
        (∑ e, z e * score C Y e) < ∑ e, planted r σ e * score C Y e := by
  have h (z : (V → I) → ℝ) : Rows z ↔ admissible z :=
    ⟨fun hz => ⟨hz.nonneg,hz.rows⟩,fun hz => ⟨hz.1,hz.2⟩⟩
  have hp : plan σ (truth r) = planted r σ := by
    funext e
    simp only [plan,truth,planted,funext_iff,MultiView.Many.reindex,Equiv.coe_fn_mk,MultiView.Many.diag]
  unfold Wins
  simp only [hp,h]
  rfl

/-- Raw theorem in explicit LP notation. All cuts use raw determinants.
Here D n is the within-view coordinate set. See Raw.recovery for distinct
coordinate counts and the additional finite acquisition guarantee. -/
theorem recovery {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (C : ∀ n, Matrix (V × D n) (V × D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.normalized (C n)) h)
    {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*Real.log n ≤ logCut (C n) (fun j => j.1 ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          ¬(admissible (planted r σ) ∧ ∀ z, admissible z → z ≠ planted r σ →
            (∑ e, z e * score (C n) Y e) < ∑ e, planted r σ e * score (C n) Y e)})
      atTop (𝓝 0) := by
  have ht := Raw.ordinary_lp r C pop weak he info
  simp_rw [literal] at ht
  exact ht

end
end RowLP.Statement
