-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Passage

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


variable {p : ℕ}

omit [Nonempty κ] in
lemma finite_bound (F : Table κ p) : ∃ B, 0 ≤ B ∧ ∀ e s, |F e s| ≤ B := by
  refine ⟨∑ e, ∑ s, |F e s|, by positivity,fun e s => ?_⟩
  have he (e) := Finset.single_le_sum (s := Finset.univ)
    (f := fun t => |F e t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  exact (he e).trans (Finset.single_le_sum
    (f := fun a => ∑ t, |F a t|) (fun _ _ => by positivity) (Finset.mem_univ e))

/-- Uniform in the reference hierarchy q. There is no assumption concerning
parity, convexity, stationarity, form of the table or concentration. -/
theorem poisson_upper {d : ℝ≥0} (hd : 0 < d) (F : Table κ p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ N in atTop, ∀ q : Hierarchy (L+1), ∃ M : Menu L p,
      poissonGraph d F N / N ≤ game d F q M + ε := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  obtain ⟨R,b,hm,rfl⟩ := choose_rate p hd
  let d := density R b
  let η := ε/2/(d:ℝ)
  have heta : 0 < η := div_pos (half_pos he) (NNReal.coe_pos.mpr hd)
  have het : (d:ℝ)*η = ε/2 := mul_div_cancel₀ _ (NNReal.coe_pos.mpr hd).ne'
  filter_upwards [eventual_moves F hb b heta] with L hl
  have hz := (error_vanish d B (2*B*b*R.u^2)).eventually (gt_mem_nhds (half_pos he))
  filter_upwards [hl,hz,eventually_gt_atTop 0] with N hn hz' hn'
  intro q
  obtain ⟨M,hu⟩ := finite_poisson_game R F hb hf hn' hm hn q
  refine ⟨M,?_⟩
  have hp : (0:ℝ) < N := by positivity
  rw [div_le_iff₀ hp]
  rw [div_lt_iff₀ hp] at hz'
  rw [het] at hu
  unfold d at hz'
  linarith

#print axioms poisson_upper

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
