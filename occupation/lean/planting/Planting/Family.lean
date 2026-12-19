module
public import Planting.Transfer

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d : ℕ} {G : Graph n m} {E : Finset (Finset (Fin m))}

abbrev Family (m : ℕ) := Finset (Finset (Fin m))

def reg (k : ℕ) (E : Family m) :=
  ∀ j : Fin m, (E.filter (j ∈ ·)).card = k

/-- Edges are sets, and the vertex set is Fin m. -/
def families (n m d k : ℕ) := univ.filter (fun E : Family m =>
  E.card = n ∧ (∀ a ∈ E, a.card = d) ∧ reg k E)

def factors (r : ℕ) (E : Family m) :=
  ((E.powerset.filter (reg r)).card:ℝ)

def matrix (n m d k : ℕ) :=
  (graphs n m d k).filter (fun G => Function.Injective (row G))

def pack (G : Graph n m) := univ.image (row G)

theorem mem_families : E ∈ families n m d k ↔
    E.card = n ∧ (∀ a ∈ E, a.card = d) ∧ reg k E := by
  simp [families]

theorem mem_matrix : G ∈ matrix n m d k ↔
    G ∈ graphs n m d k ∧ Function.Injective (row G) := by
  simp [matrix]

theorem pack_reg (hi : Function.Injective (row G)) :
    reg k (pack G) ↔ ∀ j, pop (flipG G j) true = k := by
  unfold reg pack
  simp only [filter_image, card_image_of_injective _ hi,mem_row,pop,flipG]
  rfl

theorem pack_iff (hi : Function.Injective (row G)) :
    pack G ∈ families n m d k ↔ G ∈ graphs n m d k := by
  rw [mem_families,in_graphs,pack_reg hi]
  have hc : (pack G).card = n := by
    rw [pack,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  rw [and_iff_right hc]
  simp [pack]
  intro _
  rfl

theorem pack_mem (h : G ∈ matrix n m d k) : pack G ∈ families n m d k :=
  (pack_iff (mem_matrix.mp h).2).mpr (mem_matrix.mp h).1

def subedges (G : Graph n m) (x : Fin n → Bool) :=
  (univ.filter fun i => x i = true).image (row G)

theorem reg_sub (hi : Function.Injective (row G)) (x : Fin n → Bool) :
    reg r (subedges G x) ↔
      ∀ j, (univ.filter (fun i => G i j = true ∧ x i = true)).card = r := by
  unfold reg subedges
  simp only [filter_image,card_image_of_injective _ hi,mem_row,filter_filter,and_comm]

theorem subedges_injective (hi : Function.Injective (row G)) :
    Function.Injective (subedges G) := by
  intro x y he
  have hh := image_injective hi he
  funext i
  exact Bool.eq_iff_iff.mpr (by simpa using (show (i ∈ _) ↔ i ∈ _ from Iff.of_eq
    (congrArg (fun S : Finset (Fin n) => i ∈ S) hh)))

theorem factor_count (hi : Function.Injective (row G)) : graphZ r G = factors r (pack G) := by
  unfold graphZ factors
  refine congrArg (Nat.cast (R:=ℝ)) (card_bij (fun x _ => subedges G x) ?_ ?_ ?_)
  · intro x hx
    refine mem_filter.mpr ⟨mem_powerset.mpr (image_mono (row G) (filter_subset _ _)),
      (reg_sub hi x).mpr (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ he => subedges_injective hi he
  intro E hE
  obtain ⟨ha,hb⟩ := mem_filter.mp hE
  let x := fun i => decide (row G i ∈ E)
  have he : subedges G x = E := by
    ext a
    constructor
    · intro he
      obtain ⟨i,ht,rfl⟩ := mem_image.mp he
      exact of_decide_eq_true (mem_filter.mp ht).2
    intro ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_powerset.mp ha ht)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,decide_eq_true ht⟩,rfl⟩
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,(reg_sub hi x).mp ?_⟩,he⟩
  rwa [he]

end
end Occupy.Dual
