module
public import Robustness.Charge

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Add the largest remaining charge. Drop as many roots as the new
vertices cost, including every touched root. No ordering of all the roots
or assignment of spare copies is needed. -/

variable {I : Type*} [DecidableEq I] {U A R T J : Finset I} {K : ℕ}

theorem truncate (sub : R ⊆ U) {i : I} (hi : i ∈ R) (hit : i ∈ T)
    (out : ¬T ⊆ U) :
    ∃ J ⊂ R, J ⊆ R \ T ∧ (R \ J).card ≤ T.card-1 ∧
      (J = ∅ ∨ J.card + (T \ U).card ≤ R.card) := by
  let m := min (R \ T).card (R.card - (T \ U).card)
  obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq (show m ≤ (R \ T).card from min_le_left _ _)
  have ss : J ⊆ R := hJ.trans sdiff_subset
  have hp := card_pos.mpr (show (T \ U).Nonempty from by
    obtain ⟨v,hv,hn⟩ := not_subset.mp out
    exact ⟨v,mem_sdiff.mpr ⟨hv,hn⟩⟩)
  have hs : (T ∩ R).card ≤ (T ∩ U).card :=
    card_le_card (inter_subset_inter subset_rfl sub)
  have hl := card_sdiff_add_card_inter T U
  have ht := card_pos.mpr (show (T ∩ U).Nonempty from ⟨i,mem_inter.mpr ⟨hit,sub hi⟩⟩)
  refine ⟨J,⟨ss,fun e => (mem_sdiff.mp (hJ (e hi))).2 hit⟩,hJ,?_,?_⟩
  · rw [card_sdiff_of_subset ss,hj]
    unfold m
    rw [card_sdiff]
    omega
  · rw [← card_eq_zero,hj]
    unfold m
    omega

theorem growth (hu : U ⊆ A) :
    (A ∪ T).card ≤ A.card + (T \ U).card := by
  have hs : T \ A ⊆ T \ U := fun _ h => mem_sdiff.mpr
    ⟨(mem_sdiff.mp h).1,fun e => (mem_sdiff.mp h).2 (hu e)⟩
  rw [union_comm,← card_sdiff_add_card,add_comm]
  exact Nat.add_le_add (le_refl _) (card_le_card hs)

theorem dropped (q : I → ℝ) (i : I) (hn : 0 ≤ q i) (hi : ∀ j ∈ R, q j ≤ q i)
    (hs : J ⊆ R) (le : (R \ J).card ≤ T.card-1) :
    (∑ j ∈ R, q j) ≤ den T * q i + ∑ j ∈ J, q j := by
  rw [← sum_sdiff hs]
  apply add_le_add_left
  calc
    _ ≤ ∑ _j ∈ R \ J, q i := sum_le_sum fun j hj => hi j (mem_sdiff.mp hj).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hn
      have hh : ((R \ J).card:ℝ) ≤ ((T.card-1:ℕ):ℝ) := by exact_mod_cast le
      by_cases hp : 1 ≤ T.card
      · rw [Nat.cast_sub hp,Nat.cast_one] at hh
        exact hh.trans (le_max_left _ _)
      · rw [show T.card-1 = 0 by omega,Nat.cast_zero] at hh
        exact hh.trans (den_pos _).le

theorem greedy (q : I → ℝ) (S : I → Finset I) (F : Finset I → Finset I → ℝ)
    (hk : 2 ≤ K) (mem : ∀ i, i ∈ S i) (size : ∀ i, (S i).card ≤ K)
    (step : ∀ {A R J : Finset I} {i : I}, U ⊆ A → R ⊆ U → i ∈ R → J ⊆ R \ S i →
      F A R + den (S i) * q i ≤ F (A ∪ S i) J)
    (ha : U ⊆ A) (hr : R ⊆ U) (active : ∀ i ∈ R, 0 ≤ q i ∧ ¬S i ⊆ U) :
    ∃ T : Finset I, T.card ≤ A.card+R.card+K-2 ∧ F A R + ∑ i ∈ R, q i ≤ F T ∅ := by
  induction R using Finset.strongInductionOn generalizing A with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|hne
    · exact ⟨A,by omega,by simp⟩
    obtain ⟨i,hi,hmax⟩ := R.exists_max_image q hne
    obtain ⟨hn,hout⟩ := active i hi
    obtain ⟨J,jr,hj,hcard,jc⟩ := truncate hr hi (mem i) hout
    have le := dropped q i hn hmax jr.1 hcard
    have h1 := step ha hr hi hj
    have h2 := growth (T:=S i) ha
    rcases jc with rfl|jc
    · have h3 := size i
      have h4 := card_pos.mpr hne
      have h5 := card_sdiff_add_card_inter (S i) U
      have h6 := card_pos.mpr (show (S i ∩ U).Nonempty from ⟨i,mem_inter.mpr ⟨mem i,hr hi⟩⟩)
      simp only [sum_empty] at le
      exact ⟨A ∪ S i,by omega,by linarith only [h1,le]⟩
    · obtain ⟨T,ht,hT⟩ := ih J jr (A:=A ∪ S i) (ha.trans subset_union_left) (jr.1.trans hr)
        (fun j e => active j (jr.1 e))
      exact ⟨T,by omega,by linarith only [h1,hT,le]⟩

end
end Transfer.Short
