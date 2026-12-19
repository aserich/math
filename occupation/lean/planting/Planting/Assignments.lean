module
public import Planting.JointMeans

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d : ℕ} {G : Graph n m} {E : Finset (Finset (Fin m))}

def possible (r : ℕ) (E : Family m) := E.powerset.filter (reg r)

def assignments (r : ℕ) (G : Graph n m) :=
  univ.filter (fun x : Fin n → Bool =>
    ∀ j, (univ.filter fun i => G i j = true ∧ x i = true).card = r)

theorem subedges_mem (hi : Function.Injective (row G)) {x : Fin n → Bool}
    (hx : x ∈ assignments r G) : subedges G x ∈ possible r (pack G) :=
  mem_filter.mpr ⟨mem_powerset.mpr (image_mono (row G) (filter_subset _ _)),
    (reg_sub hi x).mpr (mem_filter.mp hx).2⟩

theorem image_possible (hi : Function.Injective (row G)) (r : ℕ) :
    (assignments r G).image (subedges G) = possible r (pack G) := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun x hx => subedges_mem hi hx)) ?_
  rw [card_image_of_injective _ (subedges_injective hi)]
  have he : ((assignments r G).card : ℝ) = (possible r (pack G)).card := factor_count hi
  exact_mod_cast he.ge

theorem sum_possible (hi : Function.Injective (row G)) (f : Family m → ℝ) :
    ∑ S ∈ possible r (pack G), f S = ∑ x ∈ assignments r G, f (subedges G x) := by
  rw [← image_possible hi]
  exact sum_image (subedges_injective hi).injOn

theorem subedges_hit (hi : Function.Injective (row G)) (x : Fin n → Bool) (i : Fin n) :
    row G i ∈ subedges G x ↔ x i = true := by
  simp [subedges,hi.eq_iff]

theorem off_subedges (hi : Function.Injective (row G)) (x y : Fin n → Bool) :
    (subedges G x \ subedges G y).card = off x y := by
  have he (i) : row G i ∈ subedges G x \ subedges G y ↔
      pair x y i = (true,false) := by
    refine mem_sdiff.trans ?_
    rw [subedges_hit hi,subedges_hit hi]
    simp [pair]
  unfold off pop
  refine Eq.symm (card_bij (fun i _ => row G i) ?_ (fun _ _ _ _ h => hi h) ?_)
  · exact fun i h => (he i).mpr (mem_filter.mp h).2
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hb).1
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(he i).mp hb⟩,rfl⟩

theorem compatible_adj (X : Batch r s d) {e : Wire X} (he : e ∈ keep X) :
    Statement.compatible r e = assignments r (adj e) := by
  have hs := (mem_retained.mp he).1
  simp only [Statement.compatible,assignments,count_at e hs]

end
end Occupy.Dual
