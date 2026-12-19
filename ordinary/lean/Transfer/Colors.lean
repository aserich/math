module

public import Transfer.Base

@[expose] public section

/-! Every induced graph has a vertex of degree at most 2K-2. -/

namespace Transfer
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I] (R : I → Finset I) {K : ℕ}

def entering (S : Finset I) (i : I) := S.filter (fun j => i ∈ R j)

theorem light (hs : ∀ i, (R i).card ≤ K) {S : Finset I} (hne : S.Nonempty) :
    ∃ i ∈ S, (entering R S i).card ≤ K := by
  have h : ∑ i ∈ S, (entering R S i).card ≤ ∑ _i ∈ S, K := by
    simp only [entering,card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← card_filter]
    exact (card_le_card (show S.filter (fun i => i ∈ R j) ⊆ R j from
      fun _ x => (mem_filter.mp x).2)).trans (hs j)
  by_contra! hn
  exact not_lt_of_ge h (sum_lt_sum_of_nonempty hne hn)

def colors (K : ℕ) := 2*K-1

theorem coloring (hm : ∀ i, i ∈ R i) (hs : ∀ i, (R i).card ≤ K)
    (hk : 1 ≤ K) (S : Finset I) :
    ∃ f : I → ℕ, (∀ i ∈ S, f i < colors K) ∧
       ∀ i ∈ S, ∀ j ∈ S, j ∈ R i → f j = f i → j = i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨i,hi,hc⟩ := light R hs he
      obtain ⟨f,hf,hprop⟩ := ih (S.erase i) (erase_ssubset hi)
      let A := (R i).erase i ∪ (entering R S i).erase i
      have ha : A.card < colors K := by
        have hv : i ∈ entering R S i := mem_filter.mpr ⟨hi,hm i⟩
        have hh := card_union_le ((R i).erase i) ((entering R S i).erase i)
        rw [card_erase_of_mem (hm i),card_erase_of_mem hv] at hh
        unfold colors A
        have := hs i
        omega
      have hsub : ¬ range (colors K) ⊆ A.image f := by
        intro h
        have h' := (card_le_card h).trans card_image_le
        rw [card_range] at h'
        exact ha.not_ge h'
      obtain ⟨a,haa,had⟩ := not_subset.mp hsub
      let g (v : I) := if v = i then a else f v
      refine ⟨g,?_,?_⟩
      · intro j hj
        by_cases h : j = i
        · simpa [g,h] using mem_range.mp haa
        · simpa [g,h] using hf j (mem_erase.mpr ⟨h,hj⟩)
      · intro j hj l hl hr heq
        by_cases h : j = i
        · subst j
          by_contra hl'
          have hh : f l = a := by simpa [g,hl'] using heq
          exact had (mem_image.mpr ⟨l,mem_union_left _ (mem_erase.mpr ⟨hl',hr⟩),hh⟩)
        by_cases hl' : l = i
        · subst l
          have hh : f j = a := by simpa [g,h] using heq.symm
          have hj' : j ∈ entering R S i := mem_filter.mpr ⟨hj,hr⟩
          exact (had (mem_image.mpr ⟨j,mem_union_right _ (mem_erase.mpr ⟨h,hj'⟩),hh⟩)).elim
        exact hprop j (mem_erase.mpr ⟨h,hj⟩) l (mem_erase.mpr ⟨hl',hl⟩) hr
          (by simpa [g,h,hl'] using heq)
    · exact ⟨fun _ => 0,by simp [not_nonempty_iff_eq_empty.mp he]⟩

/-- One compatible set of objects accounts for a fixed fraction of
any specified sum. Negative weights would work as well. -/
theorem robust_set [Fintype I] (hm : ∀ i, i ∈ R i)
    (hs : ∀ i, (R i).card ≤ K) (hk : 1 ≤ K) (g : I → ℝ) :
    ∃ J : Finset I, (∀ i ∈ J, ∀ j ∈ J, j ∈ R i → j = i) ∧
      ∑ i, g i ≤ (colors K : ℝ) * ∑ i ∈ J, g i := by
  obtain ⟨f,hf,hprop⟩ := coloring R hm hs hk univ
  let classOf := fun c => univ.filter (fun i => f i = c)
  let W (c : ℕ) := ∑ i ∈ classOf c, g i
  have hp : (range (colors K)).Nonempty :=
    ⟨0,mem_range.mpr (by unfold colors; omega)⟩
  obtain ⟨a,_,ha⟩ := exists_max_image _ W hp
  refine ⟨classOf a,?_,?_⟩
  · intro i hi j hj hh
    exact hprop _ (mem_univ i) _ (mem_univ j) hh ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
  · have he : ∑ c ∈ range (colors K), W c = ∑ i, g i := by
      simp only [W,classOf,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [hf i (mem_univ _)]
    rw [← he]
    exact (sum_le_sum ha).trans (by simp [W])

end
end Transfer

