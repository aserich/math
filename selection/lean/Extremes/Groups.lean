module
public import Extremes.Split

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {X : Type} [TopologicalSpace X] {D : Fin k → Eval X}
  {S T : Finset (Fin k)} {f g : (Fin k → X) → ℝ}

/-- A list of nonoverlapping parity checks inside a single positive table. -/
def Apart (B : Finset (Finset (Fin k))) : Prop :=
  ∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T

variable {B : Finset (Finset (Fin k))}
  {F : Finset (Fin k) → (Fin k → X) → ℝ}

theorem Apart.inserted (h : Apart (insert S B)) : Apart B :=
  fun _ e _ a => h _ (mem_insert_of_mem e) _ (mem_insert_of_mem a)

theorem Apart.rest (h : Apart (insert S B)) (hS : S ∉ B) :
    Disjoint S (B.biUnion id) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨T,ht,hT⟩ := mem_biUnion.mp hj
  have hn : S ≠ T := by rintro rfl; exact hS ht
  exact disjoint_left.mp (h S (mem_insert_self _ _) T (mem_insert_of_mem ht) hn) hi hT

theorem groups_ct (hc : ∀ S ∈ B, Continuous (F S)) :
    Continuous fun w => ∏ S ∈ B, F S w :=
  continuous_finsetProd B hc

omit [TopologicalSpace X] in
theorem groups_reads (hf : ∀ S ∈ B, Reads S (F S)) :
    Reads (B.biUnion id) (fun w => ∏ S ∈ B, F S w) :=
  fun x y h => prod_congr rfl fun S hs =>
    hf S hs x y fun i hi => h i (mem_biUnion.mpr ⟨S,hs,hi⟩)

theorem groups_mean (h : ∀ j, Mean (D j)) (hd : Apart B)
    (hc : ∀ S ∈ B, Continuous (F S)) (hf : ∀ S ∈ B, Reads S (F S)) :
    tensor D (fun u => ∏ S ∈ B, F S u) = ∏ S ∈ B, tensor D (F S) := by
  induction B using Finset.induction_on with
  | empty => simpa only [prod_empty] using (tensor_mean h).const 1
  | @insert S B hs ih =>
    have a := fun T (ht : T ∈ B) => hc T (mem_insert_of_mem ht)
    have b := fun T (ht : T ∈ B) => hf T (mem_insert_of_mem ht)
    have hh := mem_insert_self S B
    simp only [prod_insert hs]
    rw [separated h (hd.rest hs) (hc S hh) (groups_ct a) (hf S hh) (groups_reads b),
      ih hd.inserted a b]

theorem groups_phi (h : ∀ j, Mean (D j)) (hd : Apart B)
    (hc : ∀ S ∈ B, Continuous (F S)) (hf : ∀ S ∈ B, Reads S (F S))
    (he : ∀ S ∈ B, tensor D (F S) = 1) :
    tensor D (fun u => phi (∏ S ∈ B, F S u)) =
    ∑ S ∈ B, tensor D (fun u => phi (F S u)) := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty,(tensor_mean h).const]
    simp [phi]
  | @insert S B hs ih =>
    have a := fun T (ht : T ∈ B) => hc T (mem_insert_of_mem ht)
    have b := fun T (ht : T ∈ B) => hf T (mem_insert_of_mem ht)
    have c := fun T (ht : T ∈ B) => he T (mem_insert_of_mem ht)
    have hh := mem_insert_self S B
    have e : tensor D (fun u => ∏ T ∈ B, F T u) = 1 :=
      (groups_mean h hd.inserted a b).trans (prod_eq_one c)
    simp only [sum_insert hs,prod_insert hs]
    rw [sep_phi h (hd.rest hs) (hc S hh) (groups_ct a) (hf S hh) (groups_reads b) (he S hh) e,
      ih hd.inserted a b c]

end
end Selection.Extremes
