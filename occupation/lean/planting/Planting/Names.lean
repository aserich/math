module
public import Planting.Family

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d : ℕ} {G : Graph n m} {E : Finset (Finset (Fin m))}

def incidence (a : Fin n ≃ ↥E) : Graph n m :=
  fun i j => decide (j ∈ (a i).val)

theorem row_incidence (a : Fin n ≃ ↥E) (i : Fin n) :
    row (incidence a) i = (a i).val := by
  ext j
  simp [incidence]

theorem incidence_injective (a : Fin n ≃ ↥E) : Function.Injective (row (incidence a)) := by
  intro i j h
  simp only [row_incidence] at h
  exact a.injective (Subtype.ext h)

theorem pack_incidence (a : Fin n ≃ ↥E) : pack (incidence a) = E := by
  ext b
  simp only [pack,mem_image,mem_univ,true_and,row_incidence]
  constructor
  · rintro ⟨i,rfl⟩
    exact (a i).property
  intro hb
  obtain ⟨i,hi⟩ := a.surjective ⟨b,hb⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def numbering (hi : Function.Injective (row G)) (he : pack G = E) : Fin n ≃ ↥E :=
  Equiv.ofBijective (fun i => (⟨row G i,he ▸ mem_image_of_mem (row G) (mem_univ i)⟩ : ↥E)) (by
    constructor
    · exact fun _ _ h => hi (congrArg Subtype.val h)
    rintro ⟨b,hb⟩
    rw [← he] at hb
    obtain ⟨i,_,hi⟩ := mem_image.mp hb
    exact ⟨i,Subtype.ext hi⟩)

theorem names (h : E ∈ families n m d k) :
    ((matrix n m d k).filter (fun G => pack G = E)).card = n.factorial := by
  let a := (Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_coe,(mem_families.mp h).1]) : Fin n ≃ ↥E)
  have he : n.factorial = (univ : Finset (Fin n ≃ ↥E)).card := by
    rw [card_univ,Fintype.card_equiv a,Fintype.card_fin]
  rw [he,eq_comm]
  refine card_bij (fun b _ => incidence b) ?_ ?_ ?_
  · intro b _
    refine mem_filter.mpr ⟨mem_matrix.mpr ⟨(pack_iff (incidence_injective b)).mp ?_,
      incidence_injective b⟩,pack_incidence b⟩
    rwa [pack_incidence]
  · intro b _ c _ h
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact (row_incidence b i).symm.trans ((congrArg (fun G => row G i) h).trans (row_incidence c i))
  intro G hG
  obtain ⟨hm,hg⟩ := mem_filter.mp hG
  let b := numbering (mem_matrix.mp hm).2 hg
  refine ⟨b,mem_univ b,?_⟩
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [← mem_row,← mem_row,row_incidence]
  rfl

end
end Occupy.Dual
