module
public import UE.Slot

@[expose] public section
namespace UE
open Real Finset
noncomputable section

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] [Nonempty A]

def Charged (P : (J → A) → Prop) (s : ℝ) :=
  (Single P ∧ 0 ≤ s) ∨ log (Fintype.card A) ≤ s

theorem feePuncture (P : (J → A) → Prop) [DecidablePred P]
    (c : J → A → ℝ) (hc : ∀ i, Code (c i)) (j : J) :
    Code (fun y : Subtype P => puncture c j y.val + log (Fintype.card A)) := by
  let f (i : J) (a : A) := if i=j then log (Fintype.card A) else c i a
  have hh (i : J) : Code (f i) := by
    by_cases hi : i=j
    · simpa [f,hi] using uniform A
    simpa [f,hi] using hc i
  refine ((productCode (D := fun _ : J => A) f hh).restrict Subtype.val
    (Subtype.val_injective (p := P))).mono ?_
  intro y
  rw [← sum_erase_add _ _ (mem_univ j),puncture]
  apply add_le_add
  · exact sum_le_sum fun i hi => by simp [f,(mem_erase.mp hi).1]
  simp [f]

theorem feeCode (P : (J → A) → Prop) [DecidablePred P] (s : ℝ) (h : Charged P s)
    (c : J → A → ℝ) (hc : ∀ i, Code (c i))
    (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Code (fun y : Subtype P => (∑ j, (1-w j) * c j (y.val j)) + s) := by
  rcases h with ⟨hu,hs'⟩|hs'
  · exact (slotCode P hu c hc w hw hs).mono fun _ => le_add_of_nonneg_right hs'
  refine (mix (fun i (y : Subtype P) => puncture c i y.val + log (Fintype.card A))
    w hw hs (feePuncture P c hc)).mono ?_
  intro y
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,hs,one_mul,punctureMix c w hs]
  exact add_le_add_right hs' _

end
end UE

