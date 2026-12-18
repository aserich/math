module
public import Erasure.Refresh

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {F G : (I → Bool) → ℝ}
    {a b c ε : ℝ} {D : I → Bias}

/-- Secants lie between the total expected increments at their two endpoints.
    No interchange of a derivative and a graph limit is needed. -/
theorem squeeze_F (ha : a ∈ Probability) (hb : b ∈ Probability)
    (hu : a ≤ b) (h : ∀ i, Monotone (step F i)) :
    let A := joint fun _ : I => coin ha
    let B := joint fun _ : I => coin hb
    (b-a)*A.E (fun s => ∑ i, step F i s) ≤ B.E F - A.E F ∧
    B.E F - A.E F ≤ (b-a)*B.E (fun s => ∑ i, step F i s) := by
  intro A B
  have hh (S : Finset I) :
      (b-a)*(∑ i ∈ S, A.E (step F i)) ≤ (joint (coins ha hb S)).E F - A.E F ∧
      (joint (coins ha hb S)).E F - A.E F ≤ (b-a)*(∑ i ∈ S, B.E (step F i)) := by
    induction S using Finset.induction_on with
    | empty => simp [show coins ha hb (∅ : Finset I) = fun _ => coin ha by ext; simp [coins], A]
    | @insert j S hj ih =>
      rw [sum_insert hj,sum_insert hj,addition _ _ _ _ hj]
      obtain ⟨hl,hr⟩ := coin_between ha hb hu (h j) S
      have ht : (b-a)*A.E (step F j) ≤ (b-a)*(joint (coins ha hb S)).E (step F j) :=
        mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)
      have ht' : (b-a)*(joint (coins ha hb S)).E (step F j) ≤ (b-a)*B.E (step F j) :=
        mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu)
      constructor <;> linarith
  rw [A.sum univ (fun s i => step F i s),B.sum univ (fun s i => step F i s)]
  simpa only [show coins ha hb (univ : Finset I) = fun _ => coin hb by ext; simp [coins],
    A,B] using hh univ

theorem mask_one (h : ε ∈ Probability) (D : I → Bias)
    (F : (I → Bool) → ℝ) (i : I) (hi : D i = coin h)
    (he : ∀ s, ∀ b, F (Function.update s i b) = F s) :
    (joint D).E (fun s => if s i then F s else 0) = ε * (joint D).E F := by
  have hx := exchange D i (coin h) (fun s => if s i then F s else 0)
  rw [← hi,Function.update_eq_self,hi] at hx
  rw [hx,← Selection.Dist.left]
  apply Selection.Dist.eq
  intro s
  rw [Selection.Dist.E,Fintype.sum_bool,he,he,coin1,coin0]
  simp


end
end OnePool.Erasure
