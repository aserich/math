-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Decor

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

variable {A B I : Type} {L N : ℕ}

lemma trans_proj [Fintype A] [Fintype B] (l : ℕ) (T : KernelTower A l) (U : KernelTower B l) :
    Projects Prod.swap l (KernelTower.prod l T U) (KernelTower.prod l U T) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_,fun a => ih (T.2 a.1) (U.2 a.2)⟩
    intro g
    simp only [KernelTower.prod,FiniteLaw.expect_bind,Prod.swap_prod_mk]
    rw [FiniteLaw.expect_comm]

lemma trans_paths (l : ℕ) (w : FinitePath (A × B) l) :
    let z := pathMap Prod.swap l w
    pathFst l z = pathSnd l w ∧ pathSnd l z = pathFst l w := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := ih w.2
    exact ⟨Prod.ext rfl h₁,Prod.ext rfl h₂⟩

namespace Decor

def combined (D : Decor L N) (E : Energy N) (Q : Question L I) (i : I → Fin N) :=
  backwardLog _ (KernelTower.prod _ D.tower Q.U) (gridExponents L) (fun z =>
    D.score E (pathFst _ z) + Q.H (pathSnd _ z) (D.state (pathFst _ z) ∘ i))

lemma insertion (D : Decor L (max N 1)) (E : Energy (max N 1))
    (Q : Question L I) (i : I → Site N) :
    together Q (D.sampled E) i = D.combined E Q i - D.free E := by
  have he := KernelTower.insertion _ (KernelTower.prod _ D.tower Q.U) (gridExponents L)
    (fun z => D.score E (pathFst _ z))
    (fun z => Q.H (pathSnd _ z) (D.state (pathFst _ z) ∘ i))
  rw [tilt_prod_fst,backwardLog_prod_fst] at he
  refine Eq.trans ?_ he.symm
  unfold together observe sampled
  rw [← backwardLog_of_projects _ (trans_proj _ (tilt _ D.tower (gridExponents L) (D.score E)) Q.U)]
  congr 1; funext w
  obtain ⟨hl,hr⟩ := trans_paths _ w
  rw [hl,hr]; rfl

end Decor

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
