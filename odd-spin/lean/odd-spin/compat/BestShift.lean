-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import BestField

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p L N : ℕ} {F : Table κ p} {d : ℝ≥0}

lemma near_reservoir {B : ℝ} (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (d : ℝ≥0) (L N : ℕ) [NeZero N] :
    AlmostMax (reservoir d F) L N (best d F L N) (2*((d:ℝ)*p*B)) := by
  let u := best d F L N
  refine ⟨(best_spec d F L N).1,?_⟩
  intro v hv
  have hh := (best_spec d F L N).2 hv
  change pressure (graphFamily d F) L N v - penalty L N v ≤
    pressure (graphFamily d F) L N u - penalty L N u at hh
  have h₁ := (abs_le.mp (reservoir_cost d hb hf N u)).2
  have h₂ := (abs_le.mp (reservoir_cost d hb hf N v)).1
  have he : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hg := le_mul_of_one_le_right (show 0 ≤ 2*((d:ℝ)*p*B) by positivity) he
  unfold u at *
  linarith

def controls (d : ℝ≥0) (F : Table κ p) (Ns : ℕ → ℕ → ℕ) (L n : ℕ) :=
  best d F L (Ns L n+1)

lemma near_sequence (d : ℝ≥0) (F : Table κ p) (Ns : ℕ → ℕ → ℕ) :
    NearSequence (reservoir d F) Ns (controls d F Ns) := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  intro L
  refine ⟨B+d,2*((d:ℝ)*p*B),Eventually.of_forall fun n => ⟨?_,?_⟩⟩
  · exact make_controlled _ _ hb hf _ d (reservoirRate_le d p _)
  · exact near_reservoir hb hf d _ _

def specific (d : ℝ≥0) (F : Table κ p) (n : ℕ) :=
  poissonGraph d F (n+1)/(↑(n+1:ℕ):ℝ)

lemma specific_bounds (d : ℝ≥0) (F : Table κ p) :
    IsBoundedUnder (· ≥ ·) atTop (specific d F) ∧ IsBoundedUnder (· ≤ ·) atTop (specific d F) := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  exact ⟨isBoundedUnder_of_eventually_ge (a := -(B*d))
    (Eventually.of_forall fun n => (abs_le.mp (pressure_bound d F hb hf (Nat.succ_pos n))).1),
    isBoundedUnder_of_eventually_le (a := B*d)
    (Eventually.of_forall fun n => (abs_le.mp (pressure_bound d F hb hf (Nat.succ_pos n))).2)⟩

lemma potential_approx (d : ℝ≥0) (F : Table κ p) (L : ℕ) :
    Tendsto (fun n => potential d F L (n+1)/((n:ℝ)+1) - specific d F n) atTop (𝓝 0) := by
  have hh := (sublinear.comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [mul_zero] at hh
  refine squeeze_zero_norm (fun n => ?_) hh
  dsimp only [specific,Function.comp_def]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← sub_div,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (potential_error _ _ _ _) (by positivity)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
