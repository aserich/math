module
public import Occupy.Admissible

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}

open scoped Classical
namespace Rep


def repeatAt (S : Finset (Fin n)) (X : Rep n d m k l) (i : ZMod l) : Prop :=
  X.v i ∈ S ∨ ∃ j, j ≠ i ∧ X.v j = X.v i

def replaceV (X : Rep n d m k l) (i : ZMod l) (a : Fin n) : Rep n d m k l :=
  Function.update X i ((a,X.x i,X.y i),(X i).2)

@[simp] theorem replaceV_here (X : Rep n d m k l) (i : ZMod l) (a : Fin n) :
    (X.replaceV i a).v i = a := by simp [v,replaceV]
theorem replaceV_there (X : Rep n d m k l) {i j : ZMod l} (h : j ≠ i) (a : Fin n) :
    (X.replaceV i a).v j = X.v j := by simp [v,replaceV,h]
theorem replaceV_back (X : Rep n d m k l) (i : ZMod l) (a : Fin n) :
    (X.replaceV i a).replaceV i (X.v i) = X := by
  funext j
  by_cases h : j = i
  · subst j
    simp [replaceV,v,x,y]
  · simp [replaceV,h]

variable [NeZero l]
theorem repeats_at (S : Finset (Fin n)) (i : ZMod l) :
    ((univ.filter fun X : Rep n d m k l => X.repeatAt S i).card * n) ≤
      Fintype.card (Rep n d m k l) * (S.card+l) := by
  let R (X : Rep n d m k l) := S ∪ univ.image X.v
  let D := univ.filter (fun X : Rep n d m k l => X.repeatAt S i)
  let F : Rep n d m k l × Fin n → Σ _ : Rep n d m k l, Fin n :=
    fun z => ⟨z.1.replaceV i z.2,z.1.v i⟩
  have he : Function.Injective F := by
    let G : (Σ _ : Rep n d m k l, Fin n) → Rep n d m k l × Fin n :=
      fun z => (z.1.replaceV i z.2,z.1.v i)
    have h : Function.LeftInverse G F := fun z => by simp [G,F,replaceV_back]
    exact h.injective
  have hh : (D ×ˢ (univ : Finset (Fin n))).card ≤ (univ.sigma R).card := by
    refine card_le_card_of_injOn F ?_ he.injOn
    rintro ⟨X,a⟩ h
    have hu : X.repeatAt S i := (mem_filter.mp (mem_product.mp h).1).2
    refine mem_sigma.mpr ⟨mem_univ _,?_⟩
    unfold R
    rw [mem_union]
    rcases hu with hs|⟨j,hj,h⟩
    · exact Or.inl hs
    · exact Or.inr (mem_image.mpr ⟨j,mem_univ _,(X.replaceV_there hj a).trans h⟩)
  rw [card_product,card_univ,Fintype.card_fin,card_sigma] at hh
  refine hh.trans ?_
  rw [← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro X _
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans (by rw [card_univ,ZMod.card])

def conflict (S : Finset (Fin n)) (X : Rep n d m k l) : Prop := ∃ i, X.repeatAt S i

theorem conflicts (S : Finset (Fin n)) :
    ((univ.filter fun X : Rep n d m k l => X.conflict S).card * n) ≤
      l * (Fintype.card (Rep n d m k l) * (S.card+l)) := by
  let R (i : ZMod l) := univ.filter (fun X : Rep n d m k l => X.repeatAt S i)
  have he : (univ.filter fun X : Rep n d m k l => X.conflict S) = univ.biUnion R := by
    ext; rw [mem_filter]; simp [R,conflict]
  rw [he]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  have h := sum_le_sum (s:=univ (α:=ZMod l)) (fun i _ => repeats_at (d:=d) (m:=m) (k:=k) S i)
  simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul,R] using h
end Rep
end
end Occupy
