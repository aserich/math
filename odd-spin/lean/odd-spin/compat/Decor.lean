-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import CavityCriterion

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

/-!
A finite conditional system with auxiliary tower. Its configuration space
has exactly N coordinates. When using the dictionary family at N=0 we
extend it by one dummy coordinate via Site N.
-/

abbrev Spins (N : ℕ) := Fin N → Spin
abbrev Energy (N : ℕ) := Spins N → ℝ

structure Decor (L N : ℕ) where
  α : Type
  [finite : Fintype α]
  U : KernelTower α (L+1)
  H : FinitePath α (L+1) → Spins N → ℝ

attribute [instance] Decor.finite

variable {L N : ℕ}

namespace Decor

abbrev space (D : Decor L N) := Spins N × D.α

def tower (D : Decor L N) := KernelTower.prod _ (emptyTower (Spins N) (L+1)) D.U

def state (D : Decor L N) (w : FinitePath D.space (L+1)) : Spins N :=
  leaf L (pathFst _ w)

def score (D : Decor L N) (E : Energy N) (w : FinitePath D.space (L+1)) :=
  E (D.state w) + D.H (pathSnd _ w) (D.state w)

def free (D : Decor L N) (E : Energy N) :=
  backwardLog _ D.tower (gridExponents L) (D.score E)

def tested (D : Decor L N) (b : Block (L+1)) (i : Fin N) (E : Energy N) :=
  backwardLog _ (KernelTower.prod _ D.tower b.T) (gridExponents L)
    (fun z => D.score E (pathFst _ z) + b.A (pathSnd _ z) (D.state (pathFst _ z) i))

lemma tested_empty (D : Decor L N) (i : Fin N) (E : Energy N) :
    D.tested (nilBlock _) i E = D.free E := by
  simp only [tested,nilBlock,add_zero,free]
  exact backwardLog_prod_fst _ _ _ _ _

lemma tested_diff (D : Decor L N) (b : Block (L+1)) (i : Fin N) (E G : Energy N) :
    |D.tested b i E - D.tested b i G| ≤ ‖E-G‖ := by
  refine backwardLog_stability _ _ _ (gridExponents_pos L) ?_
  intro w
  simp only [score,add_sub_add_right_eq_sub]
  exact norm_le_pi_norm (E-G) _

lemma tested_lipschitz (D : Decor L N) (b : Block (L+1)) (i : Fin N) :
    LipschitzWith 1 (D.tested b i) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.norm_eq_abs,dist_eq_norm,NNReal.coe_one,one_mul] using tested_diff D b i x y

lemma free_diff (D : Decor L N) (E G : Energy N) :
    |D.free E - D.free G| ≤ ‖E-G‖ := by
  refine backwardLog_stability _ _ _ (gridExponents_pos L) ?_
  intro w
  simp only [score,add_sub_add_right_eq_sub]
  exact norm_le_pi_norm (E-G) _

lemma free_lipschitz (D : Decor L N) : LipschitzWith 1 D.free :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.norm_eq_abs,dist_eq_norm,NNReal.coe_one,one_mul] using free_diff D x y

def sampled (D : Decor L (max N 1)) (E : Energy (max N 1)) : Net L N where
  α := D.space
  T := tilt _ D.tower (gridExponents L) (D.score E)
  V := D.state
  inside i := both_plain _ _ (both_prod D.U _ _ (full_read L N i)) _ _

def lift (D : Decor L N) : Decor L (N+1) where
  α := D.α
  U := D.U
  H y σ := D.H y (fun i => σ i.succ)

end Decor

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
