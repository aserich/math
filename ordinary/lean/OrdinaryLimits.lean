module
public import Robustness.Perturb
public import OrdinaryWidth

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
theorem padded_weak (h : ℝ) (hh : 0 < h) :
    ∀ᶠ n in atTop, Small (Raw.normalized (pad (o n) (C n))) h := by
  filter_upwards [pop,weak h hh] with n hn hs
  rw [Raw.compact_identity _ hn]
  exact pad_small _ hh.le hs

theorem recovery {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => o n j ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          ¬(Secure (Statement.planted r σ) w (ε/2 * log n) ∧ Exact r σ w (ε/2 * log n))})
          atTop (𝓝 0) := by
  let P := fun n => pad (o n) (C n)
  have hi : Sufficient P ε := by
    filter_upwards [info] with n hn
    intro B hb hb'
    unfold P
    rw [pad_cut]
    exact hn B hb hb'
  apply Tendsto.congr' _ (half_tolerance r P (pop.mono fun _ h => Raw.pad_positive _ h)
    (padded_weak o C pop weak) he hi)
  filter_upwards [pop] with n hn
  dsimp only [P]
  simp only [objective_eq (o n) (C n) hn]
  rfl

theorem all_perturbations {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => o n j ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          let p := Statement.planted r σ
          ¬(Statement.admissible p ∧ ∀ w', (∀ e, |w' e - w e| ≤ ε/2 * log n) →
             ∀ z, Statement.admissible z → z ≠ p → value w' z < value w' p)})
          atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (recovery r o C pop weak he info)
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hg := mul_nonneg (by positivity : 0 ≤ ε/2) (log_pos (show (1:ℝ) < n by exact_mod_cast hn)).le
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  exact ⟨σ,fun h => bad ⟨h.1.1,(perturbation_iff r σ _ hg).mp h.1⟩⟩

theorem sharp_margin {B : ℕ → Finset V} {a : ℕ → ℝ}
    (cut : ∀ᶠ n in atTop, (B n).Nonempty ∧ B n ≠ univ ∧
      boundary (weightSq (o n) (C n)) (B n) = a n ∧
      ∀ U : Finset V, U.Nonempty → U ≠ univ → a n ≤ boundary (weightSq (o n) (C n)) U)
    {ε : ℝ} (he : 0 < ε) (sep : ∀ᶠ n : ℕ in atTop, (4+ε)*log n ≤ a n)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          let p := Statement.planted r σ
          ¬(Bracket r σ w (B n) (a n/2-(1+z)*√(a n*log n)) (a n/2-(1-z)*√(a n*log n)) ∧
            (ratios p w).Nonempty ∧ BddBelow (ratios p w) ∧
            |Stability.margin p w - (a n/2-√(a n*log n))| ≤ z*√(a n*log n))})
          atTop (𝓝 0) := by
  let P := fun n => pad (o n) (C n)
  have hm : ∀ᶠ n in atTop, Minimum (P n) (B n) (a n) := by
    filter_upwards [pop,cut] with n hn ht
    unfold Minimum P
    rw [energy_eq _ _ hn]
    exact ht
  have ht := sharp r P (pop.mono fun _ h => Raw.pad_positive _ h)
    (padded_weak o C pop weak) hm he sep hz
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [pop] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  refine ⟨σ,fun h => ?_⟩
  dsimp only [P] at h
  rw [objective_eq _ _ hn] at h
  apply bad
  exact ⟨h,(limits h).1,(limits h).2.1,by
    apply accuracy (B:=B n)
    convert h using 1 <;> first | rfl | ring⟩
end RowLP.Width
