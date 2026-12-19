-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LocalExchange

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

variable {p N L : ℕ} {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma uniform_perm (π : Equiv.Perm A) (f : A → ℝ) :
    FiniteLaw.uniform.expect (fun a => f (π a)) = FiniteLaw.uniform.expect f := by
  rw [FiniteLaw.expect_uniform,FiniteLaw.expect_uniform,Equiv.sum_comp π]

lemma perm_proj (π : Equiv.Perm A) (l : ℕ) :
    Projects π l (emptyTower A l) (emptyTower A l) := by
  induction l with
  | zero => trivial
  | succ l ih => exact ⟨uniform_perm π,fun _ => ih⟩

def sidestep (π : Equiv.Perm (Fin N)) : Equiv.Perm (Spins N) :=
  π.symm.arrowCongr (Equiv.refl Spin)

def move (π : Equiv.Perm (Fin N)) (E : Energy N) :=
  fun σ => E (sidestep π.symm σ)

lemma move_lip (π : Equiv.Perm (Fin N)) : LipschitzWith 1 (move π) := by
  apply LipschitzWith.of_dist_le_mul
  intro E G
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun σ =>
    norm_le_pi_norm (E-G) (sidestep π.symm σ)

lemma dist_rotate [NeZero N] (π : Equiv.Perm (Fin N)) (F : Table κ p) (r : ℝ≥0)
    {f : Energy N → ℝ} (hf : LipschitzWith 1 f) :
    (∫ E, f (move π E) ∂distribution N F r) =
      ∫ E, f E ∂distribution N F r := by
  have hh : LipschitzWith 1 (fun E => f (move π E)) := by
    simpa only [one_mul,Function.comp_def] using hf.comp (move_lip π)
  rw [dist_eval F r hh,dist_eval F r hf]
  apply integral_congr_ae; apply ae_of_all; intro k
  refine FiniteLaw.expect_congr _ fun e => ?_
  exact uniform_perm ((Equiv.refl (Inputs k (p+1))).arrowCongr π.symm)
    (fun i => f (separate F e i))

def twistSpace (π : Equiv.Perm (Fin N)) (x : (Spins N × A) × B) :=
  ((sidestep π x.1.1,x.1.2),x.2)

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
lemma twist_paths (π : Equiv.Perm (Fin N)) (l : ℕ) (w : FinitePath ((Spins N × A) × B) l) :
    let z := pathMap (twistSpace π) l w
    pathFst l (pathFst l z) = pathMap (sidestep π) l (pathFst l (pathFst l w)) ∧
    pathSnd l (pathFst l z) = pathSnd l (pathFst l w) ∧ pathSnd l z = pathSnd l w := by
  induction l with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂,Prod.ext rfl h₃⟩

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
