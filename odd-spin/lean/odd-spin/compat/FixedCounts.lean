-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import RateErrors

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

variable {p N : ℕ} [NeZero N] {F : Table κ p} {B : ℝ}

lemma extend_rate (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (j : Fin (p+1)) (r s t : ℝ≥0) {f : Energy (N+1) → ℝ} (h : LipschitzWith 1 f) :
    |extend N F j r s f - extend N F j r t f| ≤ |(s:ℝ)-t| * B := by
  unfold extend
  rw [← integral_sub (pair_integrable F j r s h).integral_prod_left
    (pair_integrable F j r t h).integral_prod_left]
  exact abs_integral_le_bound_ae _ (ae_of_all _ fun E =>
    rate_change pair (arrival_bound hb hf j) s t (shift_lip h (liftOldEnergy E)))

lemma new_approx (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (hs : Symmetric F) (j : Fin (p+1)) (d : ℝ≥0)
    {f : Energy (N+1) → ℝ} (h : LipschitzWith 1 f) :
    |(∫ E, f E ∂distribution (N+1) F (d*↑(N+1))) -
      extend N F j (reservoirRate d p N) (intensity p d) f| ≤ newError B d p N :=
  (abs_sub_le _ _ _).trans (add_le_add (split_graph hb hf hs j d h)
    (extend_rate hb hf j _ _ _ h))

lemma old_approx (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (d : ℝ≥0) {f : Energy N → ℝ} (h : LipschitzWith 1 f) :
    |(∫ E, f E ∂distribution N F (d*N)) - (∫ E, f E ∂distribution N F (reservoirRate d p N)) -
      (∫ E, ∫ G, f (E+G)-f E ∂distribution N F (excessRate p d)
        ∂distribution N F (reservoirRate d p N))| ≤ oldError B d p N := by
  unfold distribution clauseLaw
  rw [← compoundPoisson_increment _ _ _ (finite_first (clause F) pair) h,
    sub_sub_sub_cancel_right]
  refine (rate_change pair (clause_bound hb hf) (d*N) (reservoirRate d p N + excessRate p d)
    h).trans_eq ?_
  rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,← sub_sub]
  rfl

lemma pressure_shift (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (d : ℝ≥0) {f : Energy N → ℝ} (h : LipschitzWith 1 f) :
    |(∫ E, f E ∂distribution N F (d*N)) - (∫ E, f E ∂distribution N F (reservoirRate d p N))|
      ≤ (d:ℝ)*p*B := by
  refine (rate_change pair (clause_bound hb hf) (d*N) (reservoirRate d p N)
    h).trans (mul_le_mul_of_nonneg_right ?_ hb)
  rw [← NNReal.coe_sub (reservoirRate_le d p N),abs_of_nonneg (by positivity)]
  exact reservoirRate_deficit_le d p N

#print axioms new_approx
#print axioms old_approx

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
