module

public import Transfer.Base

@[expose] public section

/-! Restore one item up to the first tight constraint. -/

namespace Transfer
open Finset
noncomputable section
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w u : P → ℝ} {c : I → ℝ} {R : Finset I}

/-- On R the residual weights are paid from the capacities c. -/
def Fits (ends : P → Finset I) (c : I → ℝ) (R : Finset I) (u : P → ℝ) : Prop :=
  ∀ S ⊆ R, mass ends u S ≤ ∑ i ∈ S, c i

theorem mass_mono (ends : P → Finset I) {u v : P → ℝ} (h : ∀ p, u p ≤ v p) (S : Finset I) :
    mass ends u S ≤ mass ends v S := by
  apply sum_le_sum
  intro p _
  split <;> simp [h]

theorem restore_one (hu : ∀ p, u p ≤ w p) (h : Fits ends c R u)
    (p : P) (hp : ends p ⊆ R) :
    ∃ v : P → ℝ, (∀ a, u a ≤ v a) ∧ (∀ a, v a ≤ w a) ∧ Fits ends c R v ∧
      (v p < w p → ∃ T ⊆ R, ends p ⊆ T ∧ mass ends v T = ∑ i ∈ T, c i) := by
  classical
  let slack (T : Finset I) := (∑ i ∈ T, c i) - mass ends u T
  let sets := R.powerset.filter (fun T => ends p ⊆ T)
  obtain ⟨T,hT,hm⟩ := exists_min_image sets slack ⟨R,by simp [sets,hp]⟩
  obtain ⟨ht,he⟩ : T ⊆ R ∧ ends p ⊆ T := by simpa [sets] using hT
  let b := min (w p-u p) (slack T)
  have hb : 0 ≤ b := le_min (sub_nonneg.mpr (hu p)) (sub_nonneg.mpr (h T ht))
  let v := fun a => u a + if p = a then b else 0
  have hv (S : Finset I) :
      mass ends v S = mass ends u S + if ends p ⊆ S then b else 0 := by
    unfold mass
    have help (a : P) : (if ends a ⊆ S then v a else 0) =
        (if ends a ⊆ S then u a else 0) + if p = a then
          (if ends p ⊆ S then b else 0) else 0 := by
      by_cases ha : p = a
      · subst a
        simp [v,ite_add_zero]
      · simp [ha,v]
    simp_rw [help,sum_add_distrib]
    simp
  refine ⟨v,?_,?_,?_,?_⟩
  · intro a
    unfold v
    split <;> simp [hb]
  · intro a
    by_cases ha : p = a
    · subst a
      simpa [v] using (le_sub_iff_add_le'.mp (show b ≤ w p-u p from min_le_left _ _))
    · simpa [v,ha] using hu a
  · intro S hS
    rw [hv]
    split
    · next hh =>
      have hbS := (show b ≤ slack T from min_le_right _ _).trans
        (hm S (by simp [sets,hS,hh]))
      exact le_sub_iff_add_le'.mp hbS
    · simpa using h S hS
  · intro hw
    refine ⟨T,ht,he,?_⟩
    rw [hv,ite_eq_left he]
    have hb' : u p+b < w p := by simpa [v] using hw
    have hbt : b = slack T := by
      rcases le_total (slack T) (w p-u p) with h1|h1
      · exact min_eq_right h1
      · have : b = w p-u p := min_eq_left h1
        linarith
    rw [hbt]
    unfold slack
    ring

theorem tight_union (hu : ∀ p, 0 ≤ u p) (h : Fits ends c R u)
    {S T : Finset I} (hs : S ⊆ R) (ht : T ⊆ R)
    (hs' : mass ends u S = ∑ i ∈ S, c i) (ht' : mass ends u T = ∑ i ∈ T, c i) :
    mass ends u (S ∪ T) = ∑ i ∈ S ∪ T, c i := by
  have hx := h (S ∩ T) (inter_subset_left.trans hs)
  exact le_antisymm (h _ (union_subset hs ht)) (by
    linarith only [mass_super ends u hu S T,hs',ht',hx,sum_union_inter (s₁ := S) (s₂ := T) (f := c)])

end
end Transfer

