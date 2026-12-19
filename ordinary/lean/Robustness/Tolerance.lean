module
public import Robustness.Coefficient

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (C : ∀ n, Joint V (D n))
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, MultiView.Information.Small (Raw.normalized (C n)) h)

include pop weak in
theorem quantitative {ε c : ℝ} (he : 0 < ε) (hnn : 0 ≤ c) (hc : c < benchmark ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => j.1 ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          let w := Statement.score (C n) Y
          ¬(Secure (Statement.planted r σ) w (c * log n) ∧ Exact r σ w (c * log n))})
          atTop (𝓝 0) := by
  obtain ⟨h,hp,ht,hu,hc'⟩ := choose_level he hc
  let a := energyLevel ε h
  have ha : 0 < a := by linarith
  have sig : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      a * log n ≤ boundary (energy (Raw.normalized (C n))) B := by
    filter_upwards [pop,weak h hp,info] with n hn hs hi
    intro B hB hB'
    have hcut : (2+ε)*log n ≤ cut (Raw.normalized (C n)) B := by
      rw [Raw.normalized_cut hn]
      exact hi B hB hB'
    unfold a energyLevel
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcut (by positivity)).trans
      (information_energy _ (Raw.normalized_pos hn) hs ht B)
  have low := lower_limit r C pop weak (fun n => a*log n) (sub_pos.mpr hu)
    (Eventually.of_forall fun n => by rw [add_sub_cancel]) sig hp
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ low
  filter_upwards [pop,eventually_gt_atTop (1:ℕ)] with n hpop hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩ good
  apply bad
  rw [same_score σ hpop x]
  have hl := (log_pos (show (1:ℝ) < n by exact_mod_cast hn)).le
  have hs := secure_display r σ (weaken good (coefficient ha hc' hl))
  exact ⟨hs,exact_of_secure r σ (mul_nonneg hnn hl) hs⟩

include pop weak in
theorem half_tolerance {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => j.1 ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          let w := Statement.score (C n) Y
          ¬(Secure (Statement.planted r σ) w (ε/2 * log n) ∧ Exact r σ w (ε/2 * log n))})
          atTop (𝓝 0) := by
  exact quantitative r C pop weak he (by positivity) (half_margin he) info


end
end RowLP.Stability
