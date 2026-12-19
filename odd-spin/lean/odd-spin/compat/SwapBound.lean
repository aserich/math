-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ExchangeSites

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

variable {p N L : ℕ} {D : Decor L N} {δ : ℝ}

lemma swap_cost (π : Equiv.Perm (Fin N)) (b : Block (L+1)) (i : Fin N) (E : Energy N)
    (h : ∀ y σ, |D.H y σ - D.H y (sidestep π σ)| ≤ δ) :
    |D.tested b (π i) E - D.tested b i (move π E)| ≤ δ := by
  have ht : Projects (twistSpace π) _
      (KernelTower.prod _ D.tower b.T) (KernelTower.prod _ D.tower b.T) :=
    Projects.prod _ (Projects.prod _ (perm_proj _ _) (refl_proj _ _)) (refl_proj _ _)
  unfold Decor.tested
  conv_lhs =>
    arg 1; rhs
    rw [← backwardLog_of_projects _ ht]
  apply backwardLog_stability _ _ _ (gridExponents_pos L)
  intro w
  obtain ⟨ha,hb,hc⟩ := twist_paths π _ w
  unfold Decor.score Decor.state
  rw [ha,hb,hc,leaf_map]
  have hr (σ : Spins N) : move π E (sidestep π σ) = E σ := by
    apply congrArg E
    funext j
    exact congrArg σ (π.apply_symm_apply j)
  rw [hr]
  change |(_ + _) - (_ + b.A _ (leaf L (pathFst _ (pathFst _ w)) (π i)))| ≤ δ
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  exact h _ _

lemma probed_swap [NeZero N] (π : Equiv.Perm (Fin N)) (F : Table κ p) (v : control L p)
    (d : ℝ≥0) (i : Fin N) (h : ∀ y σ, |D.H y σ - D.H y (sidestep π σ)| ≤ δ) :
    |probed D F v d (π i) - probed D F v d i| ≤ δ := by
  unfold probed
  rw [← dist_rotate π F _ (probe_lip _ _ _ i)]
  have hh : LipschitzWith 1 (fun E => probeAt D F v i (move π E)) := by
    simpa only [one_mul,Function.comp_def] using (probe_lip D F v i).comp (move_lip π)
  rw [← integral_sub (integrable_lipschitz_of_id _ (dist_first _ _ _) (probe_lip _ _ _ _))
    (integrable_lipschitz_of_id _ (dist_first _ _ _) hh)]
  apply abs_integral_le_bound_ae; apply ae_of_all; intro E
  dsimp only [probeAt]
  rw [← FiniteLaw.expect_sub]
  exact FiniteLaw.abs_expect_le _ fun c => swap_cost π (atom F (v,c)) i E h

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
