module
public import OrdinaryLimits

@[expose] public section
open MultiView.Many MultiView.Many.Padding MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open RowLP.Stability hiding extract pad
noncomputable section
namespace RowLP.Width
variable {V : Type*} [Fintype V] [LinearOrder V]
    {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (o : ∀ n, D n → V) (C : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.compact (o n) (C n)) h)

include pop weak
/-- Corollary 6 at every admissible coefficient. -/
theorem rounding {ε c : ℝ} (he : 0 < ε) (hnn : 0 ≤ c) (hc : c < benchmark ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => o n j ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          ¬(Secure (Statement.planted r σ) w (c * log n) ∧ Exact r σ w (c * log n))})
          atTop (𝓝 0) := by
  let P := fun n => pad (o n) (C n)
  have hi : Sufficient P ε := by
    filter_upwards [info] with n hn
    intro B hb hb'
    unfold P
    rw [pad_cut]
    exact hn B hb hb'
  apply Tendsto.congr' _ (quantitative r P (pop.mono fun _ h => Raw.pad_positive _ h)
    (padded_weak o C pop weak) he hnn hc hi)
  filter_upwards [pop] with n hn
  dsimp only [P]
  simp only [objective_eq (o n) (C n) hn]
  rfl

theorem perturbations {ε c : ℝ} (he : 0 < ε) (hnn : 0 ≤ c) (hc : c < benchmark ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => o n j ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          let p := Statement.planted r σ
          ¬(Statement.admissible p ∧ ∀ w', (∀ e, |w' e - w e| ≤ c * log n) →
             ∀ z, Statement.admissible z → z ≠ p → value w' z < value w' p)})
          atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (rounding r o C pop weak he hnn hc info)
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hg := mul_nonneg hnn (log_pos (show (1:ℝ) < n by exact_mod_cast hn)).le
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  exact ⟨σ,fun h => bad ⟨h.1.1,(perturbation_iff r σ _ hg).mp h.1⟩⟩

end RowLP.Width
