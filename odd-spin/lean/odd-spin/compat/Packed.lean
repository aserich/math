-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FreshSlot

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


variable {β : Type} [Fintype β]

def storeMark (a : β) : ℝ := ((Fintype.equivFin β) a).val

lemma store_inj : Function.Injective (storeMark (β := β)) := by
  intro a b h
  apply (Fintype.equivFin β).injective
  apply Fin.ext
  unfold storeMark at h
  exact_mod_cast h

variable [Nonempty β]

def getMark (x : ℝ) : β := Function.invFun storeMark x

@[simp] lemma get_store (x : β) : getMark (storeMark x) = x :=
  Function.leftInverse_invFun store_inj x

theorem measurable_get [MeasurableSpace β] : Measurable (getMark (β := β)) := by
  let S := Set.range (storeMark (β := β))
  apply measurable_of_measurable_on_compl_finite S (finite_range _)
  have he : Sᶜ.domRestrict (getMark (β := β)) = fun _ => Classical.arbitrary β := by
    funext x
    have hh : ¬∃ t : β, storeMark t = x.val := x.property
    simp [getMark,Function.invFun,Set.domRestrict,hh]
  rw [he]
  exact measurable_const

variable {N : ℕ}

def labels (N : ℕ) (h : RootPath ℝ N) : Fin N → β := fun i => getMark (rootArray N h i)

lemma unpack_change (h : RootPath ℝ N) (j : Fin N) (z : ℝ) :
    labels (β := β) N (replaceRoot N h j z) =
    Function.update (labels N h) j (getMark z) := by
  funext i
  unfold labels
  rw [rootArray_replace]
  by_cases hh : i=j
  · subst i; simp
  rw [Function.update_of_ne hh,Function.update_of_ne hh]

theorem measurable_labels (f : (Fin N → β) → ℝ) :
    Measurable (fun h => f (labels N h)) := by
  let : MeasurableSpace β := ⊤
  let : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
  apply (measurable_of_countable f).comp
  exact Measurable.of_eval fun i => measurable_get.comp (measurable_rootArray N i)

theorem unpack (Q : FiniteLaw β) (g : (Fin N → β) → ℝ) :
    (∫ h, g (labels N h) ∂rootLaw N (fun _ => (Q.asProbability storeMark).toMeasure)) =
    (FiniteLaw.pi (fun _ => Q)).expect g := by
  unfold labels
  rw [integral_rootArray_eq_pi (Q.asProbability storeMark).toMeasure N
    (fun z => g (fun i => getMark (z i)))]
  rw [FiniteLaw.integral_pi_asProbability (fun _ => Q) (fun _ => storeMark)]
  simp only [get_store]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
