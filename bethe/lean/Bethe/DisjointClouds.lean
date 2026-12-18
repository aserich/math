module
public import Bethe.Address

@[expose] public section
namespace Bethe.Address
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


open ProbabilityTheory

variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

/-- An event determined by a block of the product coordinates. -/
structure Reads (S : Set Address) (E : Set (Cloud A)) : Prop where
  meas : MeasurableSet E
  only : ∀ {u v}, Set.EqOn u v S → (u ∈ E ↔ v ∈ E)

variable {S T : Set Address} {E F : Set (Cloud A)}

theorem Reads.mono (h : Reads S E) (hst : S ⊆ T) : Reads T E :=
  ⟨h.meas,fun e => h.only (e.mono hst)⟩

theorem Reads.compl (h : Reads S E) : Reads S Eᶜ := ⟨h.meas.compl,fun e => not_congr (h.only e)⟩

theorem Reads.inter (h : Reads S E) (k : Reads T F) : Reads (S ∪ T) (E ∩ F) :=
  ⟨h.meas.inter k.meas,fun e => and_congr (h.only (e.mono Set.subset_union_left))
    (k.only (e.mono Set.subset_union_right))⟩

theorem Reads.factor [Nonempty A] (h : Reads S E) :
    ∃ B : Set (S → A), MeasurableSet B ∧ (fun z : Cloud A => fun a : S => z a) ⁻¹' B = E := by
  let ext (y : S → A) (a : Address) := if ha : a ∈ S then y ⟨a,ha⟩ else Classical.arbitrary A
  have hm : Measurable ext := by
    refine Measurable.of_eval fun a => ?_
    by_cases ha : a ∈ S
    · simp only [ext,dite_eq_left ha];exact measurable_pi_apply _
    simp only [ext,dite_eq_right ha];exact measurable_const
  refine ⟨ext ⁻¹' E,h.meas.preimage hm,Set.ext fun z => h.only ?_⟩
  intro a ha
  simp [ext,ha]

theorem Reads.mul [Nonempty A] (h : Reads S E) (k : Reads T F) (hd : Disjoint S T) :
    (iid ν).real (E ∩ F) = (iid ν).real E * (iid ν).real F := by
  have hi : iIndepFun (fun (i : Address) (z : Cloud A) => z i) (iid ν) :=
    iIndepFun_infinitePi (P:=fun _ => ν) (X:=fun _ z => z) fun _ => measurable_id
  have hh := hi.indepFun_set S T hd measurable_pi_apply
  obtain ⟨B,hB,eB⟩ := h.factor
  obtain ⟨C,hC,eC⟩ := k.factor
  rw [← eB,← eC,Measure.real,hh.measure_inter_preimage_eq_mul _ _ hB hC,ENNReal.toReal_mul]
  rfl

variable {I : Type} {s : Finset I} {D : I → Set Address} {B : I → Set (Cloud A)}

theorem Reads.all (h : ∀ i ∈ s, Reads (D i) (B i)) :
    Reads (⋃ i ∈ s, D i) (⋂ i ∈ s, B i) := by
  refine ⟨MeasurableSet.biInter s.countable_toSet (fun i hi => (h i hi).meas),?_⟩
  intro x y he
  simp only [Set.mem_iInter]
  exact forall_congr' fun i => forall_congr' fun hi =>
    (h i hi).only (he.mono <| fun a ha => Set.mem_iUnion₂.mpr ⟨i,hi,ha⟩)

theorem Reads.prod [Nonempty A] (h : ∀ i ∈ s, Reads (D i) (B i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j)) :
    (iid ν).real (⋂ i ∈ s, B i) = ∏ i ∈ s, (iid ν).real (B i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hh i (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    have h' i (hi : i ∈ s) j (hj : j ∈ s) := hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have he : (⋂ i ∈ insert a s, B i) = B a ∩ (⋂ i ∈ s, B i) := by ext; simp
    rw [he,prod_insert ha,← ih hh h']
    apply (h a (mem_insert_self ..)).mul ν (Reads.all hh)
    exact Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr fun hi =>
      hd a (mem_insert_self ..) i (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm

end
end Bethe.Address
