-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import BulkLimits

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

variable {p L N : ℕ} [NeZero N] {B : ℝ} {F : Table κ p}

lemma weighted_increment (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F)
    (u : Kind L → ℝ) (d : ℝ≥0) (j : Fin (p+1)) :
    |(shifted N F u (d*↑(N+1)) (scoreRate N) - total N F u (d*N) (scoreRate N)) -
      (cavity N d F u (Cavity.plain F L j) - patch N d F u)| ≤
        newError B d p N + oldError B d p N := by
  let h₁ := lift_int (N := N) F (d*↑(N+1)) (scoreRate N) u
  let h₂ := free_int (N := N) F (d*N) (scoreRate N) u
  have h₃ := gain_int (N := N) u F (Q := Cavity.plain F L j) (B := B) (fun _ => raw_fits hb hf j)
    (reservoirRate d p N) (intensity p d) (scoreRate N)
  have h₄ := gain_int (N := N) u F (Q := batch F L) (B := B) (fun _ e _ => extra_fits hb hf e)
    (reservoirRate d p N) (excessRate p d) (scoreRate N)
  have h := abs_integral_le_bound_ae (points L N (scoreRate N)) (ae_of_all _ fun z =>
    conditional_increment hb hf hs d (decorate u z) j)
  unfold onSpin onEdge at h
  unfold shifted total load cavity patch weighted
  rw [← integral_sub h₁ h₂,← integral_sub h₃ h₄]
  have hi := h₁.sub h₂
  have hj := h₃.sub h₄
  exact (le_of_eq (congrArg abs (integral_sub hi hj).symm)).trans h

theorem step_bound (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F)
    (u : Kind L → ℝ) (d : ℝ≥0) (j : Fin (p+1)) :
    |(total (N+1) F u (d*↑(N+1)) (scoreRate (N+1)) - total N F u (d*N) (scoreRate N)) -
      (cavity N d F u (Cavity.plain F L j) - patch N d F u)| ≤ jointError B d p N := by
  have h₁ := drift_bound (N := N) F u (d*↑(N+1))
  have h₂ := weighted_increment (N := N) hb hf hs u d j
  unfold jointError
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
