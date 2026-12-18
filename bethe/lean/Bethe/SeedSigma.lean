module
public import Bethe.SeedConditional

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

namespace Schedule

open GW
variable {I A : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ν : Measure A) [IsProbabilityMeasure ν]
    (R : Schedule I A) {f : (I → A) → X} (hf : Measurable f)


variable (i : I) (b : Bool)

/-- σ-algebra of events determined by the observed set and the values
there. The cut may depend on all preceding rounds. -/
@[instance_reducible] def history : MeasurableSpace (I → A) where
  MeasurableSet' := R.Visible i b
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl,fun z r hr => not_congr (h.2 z r hr)⟩
  measurableSet_iUnion := fun s h => ⟨MeasurableSet.iUnion (fun j => (h j).1),by
    intro z r hr
    simp only [Set.mem_iUnion]
    exact exists_congr fun j => (h j).2 z r hr⟩

theorem history_le : R.history i b ≤ (inferInstance : MeasurableSpace (I → A)) :=
  fun _ h => h.1

theorem ordered : R.history i false ≤ R.history i true := by
  intro E h
  refine ⟨h.1,fun z r hr => h.2 z r ⟨?_,?_⟩⟩
  · intro j
    by_cases hj : j = i
    · simp [hj,mask,R.ir]
    simpa [mask,hj] using hr.1 j
  intro j hj
  exact hr.2 j (Or.inl (by simpa [mask] using hj))

/-- Before reading i, and after adjoining precisely the observation
of i to that σ-algebra. -/
@[instance_reducible] def cut : MeasurableSpace (I → A) :=
  if b then R.history i false ⊔ MeasurableSpace.comap (fun z => z i) inferInstance
  else R.history i false

theorem cut_le : R.cut i b ≤ R.history i b := by
  cases b
  · exact le_rfl
  change R.history i false ⊔ MeasurableSpace.comap (fun z => z i) _ ≤ _
  refine sup_le (R.ordered i) (measurable_iff_comap_le.mp ?_)
  intro E hE
  refine ⟨(measurable_pi_apply i) hE,?_⟩
  intro z r hr
  change z i ∈ E ↔ r i ∈ E
  rw [hr.2 i (Or.inr ⟨rfl,rfl⟩)]

theorem prior_le : R.history i false ≤ R.cut i b := by
  cases b
  · exact le_rfl
  exact le_sup_left

theorem seen (j : I) (E : Set A) (he : MeasurableSet E) :
    MeasurableSet[R.cut i b] {z | R.mask i b z j ∧ z j ∈ E} := by
  by_cases h : b = true ∧ j = i
  · obtain ⟨hb,hj⟩ := h
    subst b j
    have hu : Measurable[R.cut i true] (fun z => z i) :=
      measurable_iff_comap_le.mpr le_sup_right
    simpa [mask] using (show MeasurableSet[R.cut i true] {z | z i ∈ E} from hu he)
  apply R.prior_le i b
  refine ⟨(R.mask_m i b j).inter ((measurable_pi_apply j) he),?_⟩
  intro z r hr
  have hh (u : I → A) : R.mask i b u j ↔ R.mask i false u j := by simp [mask,h]
  simp only [Set.mem_ofPred_eq,hh,hr.1 j]
  by_cases ht : R.mask i false z j
  · rw [hr.2 j ht]
  simp [ht]

end Schedule
end
end Bethe.Reveal
