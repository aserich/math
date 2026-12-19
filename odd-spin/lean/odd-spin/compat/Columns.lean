-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Compare

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

/-! Reindexing heterogeneous towers without coupling their coordinates. -/
variable {A B C I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

lemma finite_fubini [Fintype A] [Fintype B] [Fintype C]
    (P : FiniteLaw A) (Q : FiniteLaw B) (R : FiniteLaw C) (e : A ≃ B × C)
    (h : ∀ a, P.weight a = Q.weight (e a).1 * R.weight (e a).2) (f : B × C → ℝ) :
    P.expect (fun a => f (e a)) = Q.expect (fun b => R.expect (fun c => f (b,c))) := by
  unfold FiniteLaw.expect
  simp_rw [h,Finset.mul_sum,mul_assoc]
  rw [← Fintype.sum_prod_type (fun z : B × C => Q.weight z.1 * (R.weight z.2 * f z))]
  exact e.sum_comp (fun z => Q.weight z.1 * (R.weight z.2 * f z))

section
variable {α : K → Type} [∀ i, Fintype (α i)]

def cols (e : I ⊕ J ≃ K) (z : ∀ i, α i) :=
  ((fun i => z (e (.inl i))),fun j => z (e (.inr j)))

lemma columns_law (e : I ⊕ J ≃ K) (P : ∀ i, FiniteLaw (α i))
    (g : ((i : I) → α (e (.inl i))) × ((j : J) → α (e (.inr j))) → ℝ) :
    (FiniteLaw.pi P).expect (fun z => g (cols e z)) =
    (FiniteLaw.pi (fun i => P (e (.inl i)))).expect (fun u =>
    (FiniteLaw.pi (fun i => P (e (.inr i)))).expect (fun v => g (u,v))) := by
  let d := (Equiv.piCongrLeft α e).symm.trans (Equiv.sumPiEquivProdPi (fun z => α (e z)))
  refine finite_fubini _ _ _ d ?_ g
  intro z
  change (∏ i, (P i).weight (z i)) = _
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

lemma columns_proj (e : I ⊕ J ≃ K) (l : ℕ) (T : ∀ i, KernelTower (α i) l) :
    Projects (cols e) l (KernelTower.pi l T) (KernelTower.prod l
      (KernelTower.pi l (fun i => T (e (.inl i)))) (KernelTower.pi l (fun i => T (e (.inr i))))) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    refine ⟨?_,fun a => ih (fun i => (T i).2 (a i))⟩
    intro g
    simp only [KernelTower.prod,KernelTower.pi,FiniteLaw.expect_bind]
    exact columns_law e _ _

omit [∀ i,Fintype (α i)] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] in
lemma columns_paths (e : I ⊕ J ≃ K) (l : ℕ) (w : FinitePath ((i : K) → α i) l) :
    let z := pathMap (cols e) l w
    (∀ i, FinitePath.proj l (pathFst l z) i = FinitePath.proj l w (e (.inl i))) ∧
    (∀ i, FinitePath.proj l (pathSnd l z) i = FinitePath.proj l w (e (.inr i))) := by
  induction l with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := ih w.2
    exact ⟨fun i => Prod.ext rfl (h₁ i),fun i => Prod.ext rfl (h₂ i)⟩

end

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
