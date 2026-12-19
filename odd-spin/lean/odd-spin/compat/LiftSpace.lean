-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import NewObservable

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

variable {A B C : Type} {L N : ℕ}

lemma uniform_split [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    (e : A ≃ B × C) (g : B × C → ℝ) :
    FiniteLaw.uniform.expect (fun a => g (e a)) = FiniteLaw.uniform.expect (fun b =>
      FiniteLaw.uniform.expect (fun c => g (b,c))) := by
  refine finite_fubini _ _ _ e ?_ g
  intro a
  simp only [FiniteLaw.uniform,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  ring

def breakSpin (σ : Spins (N+1)) : Spins N × Spin := (fun i => σ i.succ,σ 0)

lemma break_proj (N l : ℕ) :
    Projects breakSpin l (emptyTower (Spins (N+1)) l)
      (KernelTower.prod l (emptyTower (Spins N) l) (emptyTower Spin l)) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_,fun _ => ih⟩
    intro g
    simp only [emptyTower,KernelTower.prod,FiniteLaw.expect_bind]
    exact uniform_split ((Fin.consEquiv (fun _ : Fin (N+1) => Spin)).symm.trans (Equiv.prodComm _ _)) g

def detach (w : Spins (N+1) × A) : (Spins N × A) × Spin :=
  ((fun i => w.1 i.succ,w.2),w.1 0)

lemma detach_proj [Fintype A] (l N : ℕ) (U : KernelTower A l) :
    Projects detach l (KernelTower.prod l (emptyTower (Spins (N+1)) l) U)
      (KernelTower.prod l (KernelTower.prod l (emptyTower (Spins N) l) U) (emptyTower Spin l)) :=
  Projects.comp l (Projects.prod l (break_proj _ _) (refl_proj l U)) (flip_projects _ _ _ _)

lemma detach_paths (l : ℕ) (w : FinitePath (Spins (N+1) × A) l) :
    let z := pathMap detach l w
    pathFst l (pathFst l z) = pathMap (fun x : Spins (N+1) => fun i => x i.succ) l (pathFst l w) ∧
    pathSnd l z = pathMap (fun x : Spins (N+1) => x 0) l (pathFst l w) ∧
    pathSnd l (pathFst l z) = pathSnd l w := by
  induction l with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂,Prod.ext rfl h₃⟩

lemma leaf_map (f : A → B) (L : ℕ) (w : FinitePath A (L+1)) :
    leaf L (pathMap f (L+1) w) = f (leaf L w) := by
  induction L with
  | zero => rfl
  | succ L ih => exact ih w.2

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
