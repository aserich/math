module
public import Bethe.Configuration

@[expose] public section
namespace Bethe.CM.Config
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

variable (C : Config) {I : Type} [Fintype I] (d : I → ℕ)

/-- Partial degree-preserving embeddings, extended by a constant off the domain. -/
def choices (z : C.V) (s : Finset I) := univ.filter (fun f : I → C.V =>
  Set.InjOn f ↑s ∧ (∀ i ∈ s, C.deg (f i) = d i) ∧ (∀ i ∉ s, f i = z))

def available (s : Finset I) (i : I) (f : I → C.V) :=
  (univ.filter (fun v => C.deg v = d i)) \ s.image f

theorem many (s : Finset I) (i : I) (f : I → C.V) :
    C.count (d i) - Fintype.card I ≤ (C.available d s i f).card :=
  (Nat.sub_le_sub_left (le_trans card_image_le (card_le_univ s)) _).trans (le_card_sdiff _ _)

theorem choices_mem {z : C.V} {s : Finset I} {f : I → C.V} :
    f ∈ C.choices d z s ↔
    Set.InjOn f ↑s ∧ (∀ i ∈ s, C.deg (f i) = d i) ∧ (∀ i ∉ s, f i = z) := by
  simp [choices]

theorem choices_extend {z : C.V} {s : Finset I} {i : I} (hi : i ∉ s)
    {f : I → C.V} (hf : f ∈ C.choices d z s) {v : C.V} (hv : v ∈ C.available d s i f) :
    Function.update f i v ∈ C.choices d z (insert i s) := by
  obtain ⟨ha,hb,hc⟩ := (C.choices_mem d).mp hf
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
  have he (j : I) (hj : j ∈ s) : Function.update f i v j = f j :=
    Function.update_of_ne (by rintro rfl;exact hi hj) _ _
  rw [C.choices_mem,coe_insert,Set.injOn_insert (by exact hi)]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j hj k hk hh
    exact ha hj hk ((he _ hj).symm.trans (hh.trans (he _ hk)))
  · rintro ⟨j,hj,h⟩
    rw [he _ hj,Function.update_self] at h
    exact hn (mem_image.mpr ⟨j,hj,h⟩)
  · rw [forall_mem_insert,Function.update_self]
    exact ⟨(mem_filter.mp hu).2,fun j hj => by rw [he _ hj];exact hb j hj⟩
  intro j hj
  rw [mem_insert,not_or] at hj
  rw [Function.update_of_ne hj.1]
  exact hc j hj.2

theorem choices_grow (z : C.V) {s : Finset I} {i : I} (hi : i ∉ s) :
    (C.choices d z s).card * (C.count (d i) - Fintype.card I) ≤
      (C.choices d z (insert i s)).card := by
  let A := (C.choices d z s).sigma (α:=fun _ => C.V) (C.available d s i)
  have he : (C.choices d z s).card * (C.count (d i) - Fintype.card I) ≤ A.card := by
    unfold A
    rw [card_sigma]
    simpa using sum_le_sum (s:=C.choices d z s) (fun f _ => C.many d s i f)
  refine he.trans (card_le_card_of_injOn (fun p => Function.update p.1 i p.2) ?_ ?_)
  · intro p hp
    exact C.choices_extend d hi (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
  rintro ⟨f,v⟩ hf ⟨g,u⟩ hg hh
  have hv : v = u := by simpa using congrFun hh i
  have heq : f = g := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (((C.choices_mem d).mp (mem_sigma.mp hf).1).2.2 i hi).trans
        (((C.choices_mem d).mp (mem_sigma.mp hg).1).2.2 i hi).symm
    simpa only [Function.update_of_ne hj] using congrFun hh j
  rw [heq,hv]

def layouts := univ.filter (fun f : I → C.V =>
  Function.Injective f ∧ ∀ i, C.deg (f i) = d i)

theorem layout_count : (∏ i, (C.count (d i) - Fintype.card I)) ≤ (C.layouts d).card := by
  let z : C.V := Classical.arbitrary _
  have aux (s : Finset I) : (∏ i ∈ s, (C.count (d i) - Fintype.card I)) ≤
      (C.choices d z s).card := by
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty]
      exact card_pos.mpr ⟨fun _ => z,(C.choices_mem d).mpr (by simp)⟩
    | @insert i s hi ih =>
      rw [prod_insert hi,mul_comm]
      exact (Nat.mul_le_mul_right _ ih).trans (C.choices_grow d z hi)
  simpa [layouts,choices] using aux univ

end
end Bethe.CM.Config
