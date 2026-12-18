module
public import Incidence.SixPorts

@[expose] public section
open Selection Finset Filter Topology Real Sockets OnePool
open Codes.MET
noncomputable section
namespace Codes.Density.Xor
open Stability
variable {k : ℕ}


theorem draw (lift : Bool) (u : Fin 3 → Fin 6)
    (hu : u = l ∨ u = r) (i : Fin 3) (f : Fin 6 → ℝ) :
    (routes (tags lift) (u i)).E f = (place lift i).E (fun j => f (u j)) := by
  rw [routes,lottery_E]
  cases lift
  · have h : lane (tags false) (u i) = {u 0,u 1,u 2} := by
      rcases hu with rfl|rfl <;> fin_cases i <;> decide
    have hn : u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 := by rcases hu with rfl|rfl <;> decide
    rw [h]
    simp [place,Selection.Dist.uniform_E,Fin.sum_univ_succ,hn.1,hn.2.1,hn.2.2]
  · have h : lane (tags true) (u i) = {u i} := by ext j; simp [lane_mem,tags]
    rw [h];simp [place,Selection.Dist.atom_E]

theorem messages (lift : Bool) (a b : Ends) (i) :
    received check (tags lift) (glue a b) (l i) = feed lift b i ∧
    received check (tags lift) (glue a b) (r i) = feed lift a i := by
  constructor
  · funext f
    unfold received feed pick
    rw [draw _ _ (Or.inl rfl)]
    simp_rw [from_right]
  funext f
  unfold received feed pick
  rw [draw _ _ (Or.inr rfl)]
  simp_rw [from_left]

theorem six (D : Fin 6 → Rate Bool) :
    stack D = D (l 0) ⋆ₛ (D (l 1) ⋆ₛ (D (l 2) ⋆ₛ
      (D (r 0) ⋆ₛ (D (r 1) ⋆ₛ D (r 2))))) := by
  simp only [stack_next,stack_nil,together_skip]
  rfl

theorem three (D : Fin 3 → Rate Bool) : stack D = D 0 ⋆ₛ (D 1 ⋆ₛ D 2) := by
  simp only [stack_next,stack_nil,together_skip]
  rfl

theorem sites (D : Fin 6 → Rate Bool) :
    stack (keepFor node D 0) = stack (D ∘ l) ∧
    stack (keepFor node D 1) = stack (D ∘ r) := by
  simp only [six,three,keepFor,nl,nr,Function.comp_apply]
  norm_num

theorem holes (D : Fin 6 → Rate Bool) (i) :
    hole fair (emptyL (node (l i))) (keepFor node D (node (l i))) (l i) =
      out fair (stack (omitAt (D ∘ l) i)) ∧
    hole fair (emptyL (node (r i))) (keepFor node D (node (r i))) (r i) =
      out fair (stack (omitAt (D ∘ r) i)) := by
  have hl (i j) : l i = l j ↔ i = j := ⟨fun h => by simpa using congrArg check h,congrArg _⟩
  have hr (i j) : r i = r j ↔ i = j := ⟨fun h => by simpa using congrArg check h,congrArg _⟩
  have hu (i j) : l i ≠ r j := by intro h;simpa using congrArg node h
  simp only [hole,emptyL,skip_together,six,three,keepFor,nl,nr,Function.comp_apply,
    omitAt,Function.update,hl,hr,hu,fun i j => (hu j i).symm]
  norm_num
end Codes.Density.Xor
