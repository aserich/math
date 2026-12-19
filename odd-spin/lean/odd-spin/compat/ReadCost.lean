-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ReadExperiments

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

variable {p L N : ℕ} {B : ℝ} {I : ℕ → Type} [∀ k,Fintype (I k)] [∀ k,DecidableEq (I k)]
    {Q : Tests κ I L}

lemma combined_lip {J : Type} (D : Decor L N) (W : Question L J) (i : J → Fin N) :
    LipschitzWith 1 (fun E => D.combined E W i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
  apply backwardLog_stability _ _ _ (gridExponents_pos L)
  intro w
  simp only [Decor.score,add_sub_add_right_eq_sub]
  exact norm_le_pi_norm (x-y) _

lemma local_lip [NeZero N] (D : Decor L N) (Q : Tests κ I L) (k : ℕ) :
    LipschitzWith 1 (fun E => localValue D E Q k) := by
  unfold localValue
  exact mean_lip _ (fun c E => (turns k).expect (fun e =>
    FiniteLaw.uniform.expect (fun i => D.combined E (Q k e c) i))) (fun c =>
      mean_lip _ (fun e E => FiniteLaw.uniform.expect (fun i => D.combined E (Q k e c) i))
        (fun e => mean_lip _ (fun i E => D.combined E (Q k e c) i) (fun _ => combined_lip _ _ _)))

lemma gain_meas [NeZero N] (D : Decor L N) (Q : Tests κ I L) (s : ℝ≥0) :
    Measurable (fun E => localGain D E s Q) := by
  have hm : Measurable (fun z : Energy N × ℕ => localValue D z.1 Q z.2) :=
    measurable_from_prod_countable_left (fun k => (local_lip D Q k).continuous.measurable)
  exact (hm.stronglyMeasurable.integral_prod_right').measurable.sub D.free_lipschitz.continuous.measurable

lemma result_weighted (h : Limited Q B) (F : Table κ p) (r : ℕ → ℝ≥0)
    (u : Kind L → ℝ) (N : ℕ) [NeZero N] (s : ℝ≥0) :
    result (experiment F r N u) s Q = weighted N F u (r N) s (scoreRate N) Q := by
  rw [result_draw h]
  refine Eq.trans ?_ (unmax (N := N) (fun n => weighted n F u (r N) s (scoreRate N) Q))
  refine Eq.trans ?_ (physical_integral (N := N) (L := L) F r
    (fun z E => localGain (decorate u z) E s Q) (fun z => gain_meas _ _ _)
    (B := B+B*s) (fun z E => (gain_bound _ _ h _).trans (by
      linarith [abs_nonneg (bareLog E),Nat.cast_nonneg (α := ℝ) z.1])))
  apply integral_congr_ae; apply ae_of_all; intro z
  dsimp only [experiment,bulkNet]
  simp_rw [draw_eq,local_formula _ _ h]

#print axioms result_weighted

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
