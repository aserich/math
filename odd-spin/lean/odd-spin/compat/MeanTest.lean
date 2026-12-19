-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FixedCounts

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

variable {p N L : ℕ} {F : Table κ p} {A : Type} [Fintype A]

lemma mean_lip (P : FiniteLaw A) (f : A → Energy N → ℝ) (h : ∀ a, LipschitzWith 1 (f a)) :
    LipschitzWith 1 (fun E => P.expect (fun a => f a E)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,← FiniteLaw.expect_sub]
  exact FiniteLaw.abs_expect_le _ fun a => by
    simpa only [Real.dist_eq] using (h a).dist_le_mul x y

def probeAt (D : Decor L N) (F : Table κ p) (v : control L p) (i : Fin N) (E : Energy N) :=
  FiniteLaw.uniform.expect (fun c => D.tested (atom F (v,c)) i E)

def presentAt (D : Decor L (N+1)) (F : Table κ p) (v : control L p) (E : Energy (N+1)) :=
  probeAt D F v 0 E

def commonAt [NeZero N] (D : Decor L (N+1)) (F : Table κ p) (v : control L p) (E : Energy (N+1)) :=
  FiniteLaw.uniform.expect (fun i : Fin N => probeAt D F v i.succ E)

lemma probe_lip (D : Decor L N) (F : Table κ p) (v : control L p) (i : Fin N) :
    LipschitzWith 1 (probeAt D F v i) :=
  mean_lip _ (fun c => D.tested (atom F (v,c)) i) (fun _ => D.tested_lipschitz _ _)

lemma common_lip [NeZero N] (D : Decor L (N+1)) (F : Table κ p) (v : control L p) :
    LipschitzWith 1 (commonAt D F v) :=
  mean_lip _ (fun i : Fin N => probeAt D F v i.succ) (fun _ => probe_lip _ _ _ _)

lemma singleton_split {I : Type} [Fintype I] [DecidableEq I] [Nonempty A] (g : (I → A) → A → ℝ) :
    (FiniteLaw.uniform : FiniteLaw (I ⊕ Unit → A)).expect
      (fun z => g (z ∘ Sum.inl) (z (.inr ()))) =
    FiniteLaw.uniform.expect (fun z => FiniteLaw.uniform.expect (g z)) := by
  have he := columns_law (Equiv.refl (I ⊕ Unit)) (fun _ => (FiniteLaw.uniform : FiniteLaw A))
    (fun z => g z.1 (z.2 ()))
  simp only [FiniteLaw.pi_uniform] at he
  refine he.trans (FiniteLaw.expect_congr _ fun i => ?_)
  have hu := only_law (fun _ => (FiniteLaw.uniform : FiniteLaw A)) (g i)
  simpa only [FiniteLaw.pi_uniform] using hu

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
