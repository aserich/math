module
public import Bethe.Component
public import Bethe.Channel

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A : Finset G.E} {e : G.E} {v u : G.V}

theorem comp_mem (A : Finset G.E) (v : G.V) : G.comp A v ∈ G.comps A :=
  mem_image_of_mem _ (mem_univ _)

theorem mem_block {S : Finset G.V} (h : S ∈ G.comps A) :
    v ∈ S ↔ G.comp A v = S := by
  conv_lhs => rw [← fiber h]
  simp only [mem_filter,mem_univ,true_and]

@[simp] theorem comp_empty (v : G.V) : G.comp ∅ v = {v} := by
  ext i
  rw [mem_comp,mem_singleton]
  exact ⟨fun h => (h.closed (S := fun z => z = v) (by simp)).mp rfl,
    fun h => by subst i; exact conn.refl v⟩

theorem prod_empty (f : Finset G.V → ℝ) :
    ∏ S ∈ G.comps ∅, f S = ∏ v : G.V, f {v} := by
  have hi : Function.Injective (G.comp ∅) := by
    intro x y h
    simpa using h
  rw [comps,prod_image hi.injOn]
  simp only [comp_empty]

def rest (A : Finset G.E) (v u : G.V) : Finset (Finset G.V) :=
  ((G.comps A).erase (G.comp A v)).erase (G.comp A u)

theorem mem_rest {S : Finset G.V} :
    S ∈ rest A v u ↔ S ≠ G.comp A u ∧ S ≠ G.comp A v ∧ S ∈ G.comps A := by
  simp only [rest,mem_erase]

theorem prod_before (h : ¬ G.conn A v u) (f : Finset G.V → ℝ) :
    ∏ S ∈ G.comps A, f S =
    f (G.comp A v) * (f (G.comp A u) * ∏ S ∈ rest A v u, f S) := by
  have hu : G.comp A u ∈ (G.comps A).erase (G.comp A v) :=
    mem_erase.mpr ⟨fun he => h (comp_eq_iff.mp he.symm),comp_mem _ _⟩
  rw [rest,mul_prod_erase _ _ hu,mul_prod_erase _ _ (comp_mem A v)]

theorem comps_insert (e : G.E) (A : Finset G.E) :
    G.comps (insert e A) =
    insert (G.comp A (G.left e) ∪ G.comp A (G.right e)) (rest A (G.left e) (G.right e)) := by
  ext S
  rw [mem_insert,mem_rest]
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    by_cases hv : v ∈ G.comp A (G.left e) ∪ G.comp A (G.right e)
    · exact Or.inl (comp_insert_of_inside hv)
    rw [comp_insert_of_outside hv]
    refine Or.inr ⟨fun he => hv (mem_union_right _ ?_),fun he => hv (mem_union_left _ ?_),comp_mem _ _⟩
    · exact mem_comp.mpr (comp_eq_iff.mp he).symm
    exact mem_comp.mpr (comp_eq_iff.mp he).symm
  rintro (rfl|⟨hu,hv,hS⟩)
  · have h := comp_insert_of_inside (A:=A) (e:=e) (v:=G.left e)
      (mem_union_left _ (mem_comp.mpr (.refl _)))
    rw [← h]
    exact comp_mem _ _
  obtain ⟨v,_,rfl⟩ := mem_image.mp hS
  have hout : v ∉ G.comp A (G.left e) ∪ G.comp A (G.right e) := by
    simp only [mem_union,mem_comp]
    rintro (h|h)
    · exact hv h.symm.comp_eq
    exact hu h.symm.comp_eq
  rw [← comp_insert_of_outside hout]
  exact comp_mem _ _

theorem prod_after (e : G.E) (A : Finset G.E) (f : Finset G.V → ℝ) :
    ∏ S ∈ G.comps (insert e A), f S =
    f (G.comp A (G.left e) ∪ G.comp A (G.right e)) *
    ∏ S ∈ rest A (G.left e) (G.right e), f S := by
  rw [comps_insert,prod_insert]
  intro h
  obtain ⟨_,hv,hs⟩ := mem_rest.mp h
  exact hv ((mem_block hs).mp (mem_union_left _ (mem_comp.mpr (.refl _)))).symm

end
end Bethe.Graph
