module
public import Occupy.Average

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {I : Type} {S : Finset I} {p q : I → Prop} {f : I → ℝ} {a : ℝ}

theorem prob_compl (h : S.Nonempty) (p : I → Prop) :
    prob S (fun x => ¬p x) = 1 - prob S p := by
  rw [prob,prob,← av_const h 1,← av_sub]
  exact av_congr fun x _ => by by_cases hp : p x <;> simp [hp,av_const h]

theorem prob_union (S : Finset I) (p q : I → Prop) :
    prob S (fun x => p x ∨ q x) ≤ prob S p + prob S q := by
  rw [prob,prob,prob,← av_add]
  apply av_mono
  intro i _
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp,hq]

theorem prob_cover (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, p i → 1 ≤ f i) :
    prob S p ≤ av S f := by
  apply av_mono
  intro i hi
  split
  · exact h1 _ hi ‹_›
  · exact h0 _ hi

theorem prob_markov (h0 : ∀ i ∈ S, 0 ≤ f i) (ha : 0 < a) :
    prob S (fun x => a ≤ f x) ≤ av S f / a := by
  rw [← av_div]
  exact prob_cover (fun i hi => div_nonneg (h0 i hi) ha.le) fun _ _ h => (one_le_div ha).mpr h

theorem prob_subset (h : S.Nonempty) (q : I → Prop) :
    prob S q ≤ 1 := by
  apply av_le h
  intro i _
  split <;> norm_num

theorem prob_congr (h : ∀ i ∈ S, p i ↔ q i) : prob S p = prob S q :=
  le_antisymm (prob_mono fun i hi => (h i hi).mp) (prob_mono fun i hi => (h i hi).mpr)

theorem prob_submodel {T : Finset I} (ht : T ⊆ S) (p : I → Prop) :
    prob T p * prob S (fun i => i ∈ T) ≤ prob S p := by
  rw [prob_card,prob_card,prob_card,filter_mem_eq_inter,inter_eq_right.mpr ht]
  by_cases he : T.card = 0
  · simp only [he,Nat.cast_zero,div_zero,zero_mul]
    positivity
  have hh : T.filter p ⊆ S.filter p := filter_subset_filter _ ht
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hh) (by positivity)

theorem rare {α : Type*} {l : Filter α} {f : α → ℝ} (h : ∀ i, 0 ≤ f i)
    (hu : ∀ ε > 0, ∀ᶠ i in l, f i < ε) : Tendsto f l (𝓝 0) := by
  exact tendsto_order.mpr ⟨fun _ h0 => Eventually.of_forall fun i => h0.trans_le (h i),hu⟩
end
end Occupy
