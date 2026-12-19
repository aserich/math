-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LocalMean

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

variable {p N L : ℕ} [NeZero N] {I : ℕ → Type} [∀ k,Fintype (I k)] [∀ k,DecidableEq (I k)]

def averageGain (D : Decor L N) (F : Table κ p) (r s : ℝ≥0) (Q : Tests κ I L) :=
  ∫ E, localGain D E s Q ∂distribution N F r

def averagedFree (D : Decor L N) (F : Table κ p) (r : ℝ≥0) :=
  ∫ E, D.free E ∂distribution N F r

lemma average_new (D : Decor L N) (F : Table κ p) (j : Fin (p+1)) (r s : ℝ≥0)
    {f : Energy (N+1) → ℝ} (hf : LipschitzWith 1 f) (Q : Tests κ I L)
    (h : ∀ (E : Energy N) k, localValue D E Q k =
      (turns k).expect (fun e => FiniteLaw.uniform.expect (fun i =>
        f (liftOldEnergy E + incident F j e i)))) :
    averageGain D F r s Q = extend N F j r s f - averagedFree D F r := by
  unfold averageGain localGain extend averagedFree
  rw [← integral_sub (pair_integrable F j r s hf).integral_prod_left
    (integrable_lipschitz_of_id _ (dist_first N F r) D.free_lipschitz)]
  apply integral_congr_ae; apply ae_of_all; intro E
  simp only [h,cloud_eval F j s (shift_lip hf (liftOldEnergy E))]

lemma average_old (D : Decor L N) (F : Table κ p) (r s : ℝ≥0) :
    averageGain D F r s (batch F L) =
      ∫ E, ∫ G, D.free (E+G)-D.free E ∂distribution N F s ∂distribution N F r := by
  apply integral_congr_ae; apply ae_of_all; intro E
  have hh := shift_lip D.free_lipschitz E
  dsimp only [localGain]
  rw [integral_sub (integrable_lipschitz_of_id _ (dist_first N F s) hh) (integrable_const _),
    integral_const,probReal_univ,one_smul,dist_eval F s hh]
  simp only [batch_value]

def onSpin (d : ℝ≥0) (F : Table κ p) (D : Decor L N) (j : Fin (p+1)) :=
  averageGain D F (reservoirRate d p N) (intensity p d) (Cavity.plain F L j)

def onEdge (d : ℝ≥0) (F : Table κ p) (D : Decor L N) :=
  averageGain D F (reservoirRate d p N) (excessRate p d) (batch F L)

theorem conditional_increment {F : Table κ p} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F) (d : ℝ≥0)
    (D : Decor L N) (j : Fin (p+1)) :
    |(averagedFree D.lift F (d*↑(N+1)) - averagedFree D F (d*N)) -
      (onSpin d F D j - onEdge d F D)| ≤ newError B d p N + oldError B d p N := by
  have h₁ := new_approx hb hf hs j d D.lift.free_lipschitz
  have h₂ := old_approx hb hf d D.free_lipschitz
  rw [onSpin,onEdge,average_new D F j _ _ D.lift.free_lipschitz _ (fun E => plain_value D E F j),
    average_old]
  unfold averagedFree
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
