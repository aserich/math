module
public import Cycles.Gibbs

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

variable {I J : Type} [LinearOrder J]

/-- Earlier coordinates of a restricted scan. -/
def before (r : I → J) (s : Finset I) (i : I) := s.filter (fun j => r j < r i)

@[simp] theorem mem_before {r : I → J} {s : Finset I} {i j : I} :
    j ∈ before r s i ↔ j ∈ s ∧ r j < r i := mem_filter

variable [DecidableEq I]

theorem scan_induction (r : I → J) (hr : Function.Injective r)
    {P : Finset I → Prop} (s : Finset I) (base : P ∅)
    (step : ∀ a t, (∀ x ∈ t, r x < r a) → P t → P (insert a t)) : P s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rwa [h]
    obtain ⟨a,ha,hm⟩ := exists_max_image s r h
    rw [← insert_erase ha]
    refine step a _ ?_ (ih _ (erase_ssubset ha))
    intro x hx
    exact lt_of_le_of_ne (hm x (mem_of_mem_erase hx)) (fun h' => (mem_erase.mp hx).1 (hr h'))

theorem telescope (r : I → J) (hr : Function.Injective r)
    (s : Finset I) (F : Finset I → ℝ) :
    ∑ i ∈ s, (F (insert i (before r s i)) - F (before r s i)) = F s - F ∅ := by
  induction s using scan_induction r hr with
  | base => simp
  | step a t ht ih =>
    have ha : a ∉ t := fun h => lt_irrefl _ (ht _ h)
    have he : before r (insert a t) a = t := by
      ext x
      simp only [mem_before, mem_insert]
      exact ⟨fun h => h.1.resolve_left fun e => (ne_of_lt h.2) (congrArg r e),
        fun h => ⟨Or.inr h, ht _ h⟩⟩
    have hp (i : I) (hi : i ∈ t) : before r (insert a t) i = before r t i := by
      unfold before
      rw [filter_insert, ite_eq_right (not_lt_of_ge (ht _ hi).le)]
    rw [sum_insert ha, he]
    refine (congrArg (_ + ·) (sum_congr (rfl : t = t) (fun i hi =>
      show F (insert i (before r (insert a t) i)) - F (before r (insert a t) i) =
        F (insert i (before r t i)) - F (before r t i) by rw [hp i hi]))).trans ?_
    rw [ih]
    ring

variable [Fintype I]

abbrev Priority (I : Type) [Fintype I] := I ≃ Fin (Fintype.card I)
instance priorityNonempty (I : Type) [Fintype I] : Nonempty (Priority I) :=
  ⟨Fintype.equivFin I⟩

def past (r : Priority I) (i : I) := before (fun x => r x) univ i

omit [DecidableEq I] in
@[simp] theorem mem_past {r : Priority I} {i j : I} : j ∈ past r i ↔ r j < r i := by
  simp [past]

theorem scan (r : Priority I) (F : Finset I → ℝ) :
    ∑ i, (F (insert i (past r i)) - F (past r i)) = F univ - F ∅ :=
  telescope _ r.injective _ F

/-- Cut along a vector of priorities, allowing arbitrary finite ordered keys. -/
theorem telescope_cut (r : I → J) (hr : Function.Injective r) (s : Finset I)
    (hs : ∀ i ∈ s, ∀ j, r j < r i → j ∈ s) (F : Finset I → ℝ) :
    ∑ i ∈ s, (F (insert i (before r univ i)) - F (before r univ i)) = F s - F ∅ := by
  rw [← telescope r hr s F]
  apply sum_congr rfl
  intro i hi
  have h : before r univ i = before r s i := by
    ext j
    simp only [mem_before, mem_univ, true_and]
    exact ⟨fun h => ⟨hs i hi j h,h⟩, And.right⟩
  rw [h]

end
end Cycles
