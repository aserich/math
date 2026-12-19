-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import OAI.Probability.DilutedSpin.Main

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open OAI.DilutedSpinGlass

/-! A parity-free lower bound. OpenAI's hierarchy and physical pressure
are used without changing the model or any of the upstream proofs. -/
namespace OddLower

noncomputable section

theorem lower {r : ℕ} (M : Model (r+1)) (hα : 0 < M.alpha)
    (hθ : Integrable (fun z : InteractionSample (r+1) => ‖z.1‖) M.disorder.toMeasure)
    (hh : Integrable (fun h : ℝ => |h|) M.field.toMeasure)
    (hs : ∀ e : Equiv.Perm (Fin (r+1)),
        ∀ᵐ z ∂M.disorder.toMeasure, ∀ s, z.1 s = z.1 (fun i => s (e i))) :
    variationalValue M ≤ liminf (pressure M) atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k,ζ,m,hm,hf⟩ := symmetric_trial_lower M hα hθ hh
    (fun e => IdentDistrib.of_ae_eq measurable_fst.aemeasurable
      ((hs e).mono (fun _ hz => funext hz))) hε
  exact (variationalValue_le_functional_integrable M hθ hh k ζ m hm).trans hf

def sample (p : ℕ) (b : ℝ) : InteractionSample p :=
  (fun s => b * ∏ i, spin (s i), Real.cosh b, Real.tanh b, fun _ => spin)

def fair {Ω : Type} [MeasurableSpace Ω] (x y : Ω) : ProbabilityMeasure Ω :=
   ⟨(2:ℝ≥0∞)⁻¹ • Measure.dirac x + (2:ℝ≥0∞)⁻¹ • Measure.dirac y, by
    constructor
    simp [ENNReal.inv_two_add_inv_two]⟩

theorem fair_ae {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (x y : Ω) {p : Ω → Prop}
    (hx : p x) (hy : p y) : ∀ᵐ z ∂(fair x y).toMeasure, p z := by
  apply ae_add_measure_iff.mpr
  constructor
  · apply Measure.ae_smul_measure
    simpa using hx
  · apply Measure.ae_smul_measure
    simpa using hy

def model (p : ℕ) (α : ℝ≥0) (β : ℝ) : Model p where
  alpha := α
  disorder := fair (sample p β) (sample p (-β))
  field := ⟨Measure.dirac 0, inferInstance⟩

theorem fair_integrable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (x y : Ω)
    {f : Ω → ℝ} (hf : Measurable f) : Integrable f (fair x y).toMeasure := by
  refine (integrable_const (μ := (fair x y).toMeasure) (max ‖f x‖ ‖f y‖)).mono'
    hf.aestronglyMeasurable ?_
  exact fair_ae x y (le_max_left _ _) (le_max_right _ _)

theorem sample_invariant {p : ℕ} (b : ℝ) (e : Equiv.Perm (Fin p))
    (s : Fin p → Spin) :
    (sample p b).1 s = (sample p b).1 (fun i => s (e i)) := by
  change b * ∏ i, spin (s i) = b * ∏ i, spin (s (e i))
  rw [Equiv.prod_comp e (fun i => spin (s i))]

/-- At every positive arity, including all odd arities, the *unrestricted*
hierarchical infimum of the fair signed-product model is a lower bound. -/
theorem signed_lower (r : ℕ) {α : ℝ≥0} (hα : 0 < α) (β : ℝ) :
    variationalValue (model (r+1) α β) ≤ liminf (pressure (model (r+1) α β)) atTop := by
  apply lower _ hα
  · exact fair_integrable _ _ measurable_fst.norm
  · exact integrable_dirac (by simp)
  · intro e
    exact fair_ae _ _ (sample_invariant β e) (sample_invariant (-β) e)

theorem cubic_lower {α : ℝ≥0} (hα : 0 < α) (β : ℝ) :
    variationalValue (model 3 α β) ≤ liminf (pressure (model 3 α β)) atTop :=
  signed_lower 2 hα β

#print axioms signed_lower
#print axioms cubic_lower

end
end OddLower
