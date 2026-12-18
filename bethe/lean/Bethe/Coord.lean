module
public import Bethe.Product

@[expose] public section
namespace Bethe.Dist
noncomputable section
open Finset Real
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- Independent coordinates with possibly different distributions. -/
def coords (p : I → Dist X) : Dist (I → X) :=
  ⟨fun σ => ∏ i, p i (σ i), fun _ => prod_nonneg fun _ _ => nn _ _, by
    rw [← Fintype.prod_sum (κ := fun _ : I => X) (fun i a => p i a)]
    simp⟩

theorem coord_resample (p : I → Dist X) (i : I) (f : (I → X) → ℝ) :
    (coords p).E (fun σ => (p i).E (fun a => f (Function.update σ i a))) =
      (coords p).E f := by
  let e := (switch_switch (X := X) i).toPerm
  have hw (z : (I → X) × X) :
      ((coords p).prod (p i)) z = ((coords p).prod (p i)) (e z) := by
    change (∏ j, p j (z.1 j)) * p i z.2 =
      (∏ j, p j (Function.update z.1 i z.2 j)) * p i (z.1 i)
    rw [← prod_erase_mul _ _ (mem_univ i),
      ← prod_erase_mul _ (fun j => p j (Function.update z.1 i z.2 j)) (mem_univ i)]
    have hd : ∏ j ∈ univ.erase i, p j (Function.update z.1 i z.2 j) =
        ∏ j ∈ univ.erase i, p j (z.1 j) := prod_congr rfl
        (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
    rw [hd,Function.update_self,mul_right_comm]
  have h := transfer _ _ e hw (fun z => f z.1)
  rw [prod_E,prod_E] at h
  simp only [const] at h
  exact h

theorem coord_marginal (p : I → Dist X) (i : I) (f : X → ℝ) :
    (coords p).E (fun σ => f (σ i)) = (p i).E f := by
  rw [← coord_resample p i]
  simp only [Function.update_self,const]

theorem coord_pair (p : I → Dist X) {i j : I} (h : i ≠ j) (f : X × X → ℝ) :
    (coords p).E (fun σ => f (σ i,σ j)) = ((p i).prod (p j)).E f := by
  rw [← coord_resample p j,prod_E]
  simp only [Function.update_self,Function.update_of_ne h]
  exact coord_marginal p i fun a => (p j).E fun b => f (a,b)

end
end Bethe.Dist
