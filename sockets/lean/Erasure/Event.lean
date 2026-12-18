module
public import Erasure.Success

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] {C K : X → Prop}
    {A B : Finset X} {x y : X} {a b : ℝ} {n k d m u : ℕ}
open scoped Classical

def mark (C : Prop) := if C then (1:ℝ) else 0
def chance [Nonempty X] (C : X → Prop) := (Selection.Dist.uniform X).E (fun x => mark (C x))
theorem mark_nn (C : Prop) : 0 ≤ mark C := by unfold mark;split <;> norm_num

omit [Fintype X] [DecidableEq X] in
theorem mark_mono (h : ∀ x, C x → K x) (x : X) : mark (C x) ≤ mark (K x) := by
  by_cases hh : C x
  · simp [mark,hh,h x hh]
  simpa only [mark,ite_eq_right hh] using mark_nn (K x)

omit [Fintype X] [DecidableEq X] in
theorem mark_bound (S : Finset I) (f : I → X → Prop)
    (h : ∀ x, C x → ∃ j ∈ S, f j x) (x : X) :
    mark (C x) ≤ ∑ j ∈ S, mark (f j x) := by
  by_cases hx : C x
  · obtain ⟨j,hj,hf⟩ := h x hx
    refine le_trans ?_ (single_le_sum (f := fun j => mark (f j x)) (fun _ _ => mark_nn _) hj)
    simp [mark,hx,hf]
  rw [mark,ite_eq_right hx];exact sum_nonneg fun _ _ => mark_nn _

variable [Nonempty X]

omit [DecidableEq X] in
theorem union_bound (S : Finset I) (f : I → X → Prop)
    (h : ∀ x, C x → ∃ j ∈ S, f j x) :
    chance C ≤ ∑ j ∈ S, chance (f j) := by
  have hh := (Selection.Dist.uniform X).mono (mark_bound S f h)
  rw [Selection.Dist.sum _ S (fun x j => mark (f j x))] at hh
  exact hh

omit [DecidableEq X] in
theorem chance_nn (C : X → Prop) : 0 ≤ chance C :=
  (Selection.Dist.uniform X).nonneg fun _ => mark_nn _

omit [DecidableEq X] in
theorem chance_mono (h : ∀ x, C x → K x) : chance C ≤ chance K :=
  (Selection.Dist.uniform X).mono (mark_mono h)

omit [Nonempty X] in
theorem mark_card (A : Finset X) : ∑ x, mark (x ∈ A) = (A.card:ℝ) := by
  have he (x : X) : mark (x ∈ A) = (if x ∈ A then (1:ℝ) else 0) := by
    by_cases h : x ∈ A <;> simp [h,mark]
  simp only [he,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one]


end
end OnePool.Erasure
