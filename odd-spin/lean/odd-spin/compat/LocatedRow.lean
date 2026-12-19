-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LocalSwap

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p l L N : ℕ}

def factor (u : Kind L → ℝ) (i : Place L N) (x : FinitePath (Spins N) (L+1))
    (y : FinitePath (Alphabet i.1.1) (L+1)) :=
  modulator u i.1 (leaf L x i.2) y

lemma log_eq (u : Kind L → ℝ) (w : Fin l → Place L N) (E : Energy N) :
    (located u w).score E = HeterogeneousMarks.logWeight
      (fun x => E (leaf L x)) w (factor u) := by
  funext y
  change FinitePath (Spins N × Row (A := fun i : Place L N => Alphabet i.1.1) w) (L+1) at y
  simp only [HeterogeneousMarks.logWeight,physical_eq_fst,mark_eq_pathMap]
  rfl

lemma tower_eq (u : Kind L → ℝ) (w : Fin l → Place L N) :
    (located u w).tower = HeterogeneousMarks.tower w _ (emptyTower (Spins N) (L+1))
      (fun i => prior i.1.1) := (tower_eq_prod w (L+1) (emptyTower (Spins N) (L+1)) (fun i => prior i.1.1)).symm

lemma row_eq (u : Kind L → ℝ) (w : Fin l → Place L N) (E : Energy N) :
    (located u w).free E = HeterogeneousMarks.root (emptyTower (Spins N) (L+1))
      (fun i : Place L N => prior i.1.1) (gridExponents L) (fun x => E (leaf L x))
      w (factor u) := by
  rw [Decor.free,log_eq,tower_eq]; rfl

lemma row_cons (u : Kind L → ℝ) (w : Fin l → Place L N) (i : Place L N) (E : Energy N) :
    |(located u (Fin.cons i w)).free E - (located u w).free E| ≤ 1 := by
  rw [row_eq,row_eq]
  exact root_cons_bound _ _ _ (gridExponents_pos L) _ _ _ _ (fun x y => log_le _ _ _ _)

def bareLog (E : Energy N) := Real.log (FiniteLaw.uniform.expect (fun σ => Real.exp (E σ)))

lemma bare_control (D : Decor L N) (E : Energy N) {B : ℝ} (h : ∀ y σ, |D.H y σ| ≤ B) :
    |D.free E - bareLog E| ≤ B := by
  rw [bareLog,← empty_mean L _ (gridExponents_pos L) (gridExponents_last L) E,
    ← backwardLog_prod_fst _ _ D.U]
  apply backwardLog_stability _ _ _ (gridExponents_pos L)
  intro w
  unfold Decor.score Decor.state
  rw [add_sub_cancel_left]
  exact h _ _

lemma bare_lip (N : ℕ) : LipschitzWith 1 (bareLog (N := N)) := by
  apply LipschitzWith.of_dist_le_mul
  intro E G
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,bareLog,bareLog,
    ← empty_mean 0 _ (gridExponents_pos 0) (gridExponents_last 0) E,
    ← empty_mean 0 _ (gridExponents_pos 0) (gridExponents_last 0) G]
  exact backwardLog_stability _ _ _ (gridExponents_pos 0)
    (fun w => norm_le_pi_norm (E-G) (leaf 0 w))

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
