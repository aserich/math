import DistinctLimit

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace CSP

open Counts Bulk Fusion

variable {κ : Type} {p n : ℕ}

/-- Permutations of input slots are explicit in the variational game only. -/
abbrev Order (p : ℕ) := Equiv.Perm (Fin (p+1))

def shuffle (F : Table κ p) : Table (κ × Order p) p :=
  fun z s => F z.1 (s ∘ z.2)

def align (j k : Fin (p+1)) : Order p :=
  (finSuccEquiv' j).trans (finSuccEquiv' k).symm

lemma align_eq {X : Type} (j k : Fin (p+1)) (s : X) (x : Fin p → X)
    (i : Fin (p+1)) : join j s x i = join k s x (align j k i) := by
  by_cases h : i = j
  · subst i
    have hh : align j k j = k := by
      apply (finSuccEquiv' k).injective
      simp [align]
    rw [hh,join_head,join_head]
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    have hh : align j k (j.succAbove l) = k.succAbove l := by
      apply (finSuccEquiv' k).injective
      simp [align]
    rw [hh,join_tail,join_tail]

theorem shuffled (F : Table κ p) : Bulk.Symmetric (shuffle F) := by
  intro j k
  refine ⟨Equiv.prodCongr (Equiv.refl κ) (Equiv.mulLeft (align j k)),?_⟩
  intro e s x
  exact congrArg (F e.1) (funext fun i => align_eq j k s x (e.2 i))

/-- Each slot receives its own independent fair bit, including at a repeated variable. -/
abbrev Labels (κ : Type) (p : ℕ) := κ × (Fin (p+1) → Spin)

def mask (x s : Spin) := if x then !s else s

def signed (F : Table κ p) : Table (Labels κ p) p :=
  fun z s => F z.1 (fun i => mask (z.2 i) (s i))

def trialTable (F : Table κ p) := shuffle (signed F)

def switch (j : Fin (p+1)) (z : Labels κ p × Order p) : Labels κ p × Order p :=
  ((z.1.1, fun i => if z.2 i = j then !z.1.2 i else z.1.2 i), z.2)

theorem switch_self (j : Fin (p+1)) :
    Function.Involutive (switch (κ := κ) j) := by
  rintro ⟨⟨a,x⟩,π⟩
  unfold switch
  simp only [Prod.mk.injEq,true_and,and_true]
  funext i
  split_ifs <;> simp

lemma mask_not (x s : Spin) : mask (!x) s = mask x (!s) := by
  cases x <;> simp [mask]

theorem slot_flip (F : Table κ p) (j : Fin (p+1)) (z : Labels κ p × Order p)
    (s : Spin) (x : Fin p → Spin) :
    trialTable F (switch j z) (join j s x) = trialTable F z (join j (!s) x) := by
  unfold trialTable shuffle signed switch
  apply congrArg (F z.1.1)
  funext i
  dsimp only [Function.comp_def]
  by_cases h : z.2 i = j
  · simp only [h,ite_true,join_head,mask_not]
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
    rw [ite_eq_right h,← hl,join_tail,join_tail]

theorem unary_reversal (F : Table κ p) : Reversible (trialTable F) := by
  refine ⟨fun j => (switch_self j).toPerm _,?_⟩
  intro L v e s y
  unfold pay lastCost
  congr 1
  funext t
  exact slot_flip F v.1 e s t

end CSP


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
