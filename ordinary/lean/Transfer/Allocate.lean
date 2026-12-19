module

public import Transfer.Restore

@[expose] public section

/-! Greedy construction of a full local payment. No flow theorem is assumed. -/

namespace Transfer
open Finset
noncomputable section
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}

def away (c : I → ℝ) (i j : I) := if j = i then 0 else c j

theorem away_sum (c : I → ℝ) (i : I) (S : Finset I) :
    (∑ j ∈ S, away c i j) = ∑ j ∈ S.erase i, c j := by
  rw [show S.erase i = S.filter (fun j => j ≠ i) by ext; simp [and_comm], sum_filter]
  simp [away]

theorem away_sum' (c : I → ℝ) {S : Finset I} (hi : i ∈ S) :
    (∑ j ∈ S, away c i j) = (∑ j ∈ S, c j) - c i := by
  rw [away_sum,eq_sub_iff_add_eq]
  exact sum_erase_add _ c hi

namespace Region
variable (R : Region ends w c K i)

/-- At every stage all processed items reduced in weight lie within
one tight set. It contains i even in the absence of reductions. -/
structure Ready (A : Finset P) (u : P → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ u p
  upper : ∀ p, u p ≤ w p
  localize : ∀ p, u p < w p → i ∈ ends p ∧ ends p ⊆ R.set
  fits : Fits ends (away c i) R.set u
  sat : ∃ S ⊆ R.set, i ∈ S ∧ mass ends u S = (∑ j ∈ S, away c i j) ∧
    ∀ p ∈ A, u p < w p → ends p ⊆ S

theorem init (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c M) (hM : K ≤ M) :
    ∃ u, R.Ready ∅ u := by
  let u (p : P) := if i ∈ ends p ∧ ends p ⊆ R.set then 0 else w p
  have hn (p : P) : 0 ≤ u p := by unfold u; split <;> simp [hw]
  have hf : Fits ends (away c i) R.set u := by
    intro S hS
    rw [away_sum,show mass ends u S = mass ends w (S.erase i) from ?_]
    · exact hb _ ((card_le_card ((erase_subset _ _).trans hS)).trans (R.size.trans hM))
    apply sum_congr rfl
    intro p _
    have he : ends p ⊆ S.erase i ↔ i ∉ ends p ∧ ends p ⊆ S := by
      constructor
      · exact fun h => ⟨fun h' => notMem_erase i _ (h h'),h.trans (erase_subset _ _)⟩
      · exact fun h j hj => mem_erase.mpr ⟨fun heq => h.1 (heq ▸ hj),h.2 hj⟩
    by_cases hi : i ∈ ends p <;> by_cases hp : ends p ⊆ S
    · simp [hp,he,u,hi,hp.trans hS]
    all_goals simp [hp,he,u,hi]
  refine ⟨u,hn,?_,?_,hf,{i},singleton_subset_iff.mpr R.mem,mem_singleton_self i,?_,by simp⟩
  · intro p
    unfold u
    split <;> simp [hw]
  · intro p hp
    by_contra h
    simp [u,h] at hp
  · apply le_antisymm (hf _ (singleton_subset_iff.mpr R.mem))
    simpa [away] using mass_nonneg ends u hn {i}

theorem prepare (hw : ∀ p, 0 ≤ w p) (hb : Budget ends w c M) (hM : K ≤ M)
    (A : Finset P) : ∃ u, R.Ready A u := by
  classical
  induction A using Finset.induction_on with
  | empty => exact R.init hw hb hM
  | @insert p A _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨S,hs,hsi,he,ha⟩ := hu.sat
    by_cases hp : u p < w p
    · obtain ⟨v,hm,hb',hf,ht⟩ := restore_one hu.upper hu.fits p (hu.localize p hp).2
      have hn (b : P) := (hu.nonneg b).trans (hm b)
      have hloc (b : P) (h : v b < w b) := hu.localize b ((hm b).trans_lt h)
      have hs' : mass ends v S = ∑ j ∈ S, away c i j :=
        le_antisymm (hf S hs) (he ▸ mass_mono ends hm S)
      refine ⟨v,hn,hb',hloc,hf,?_⟩
      by_cases hp' : v p < w p
      · obtain ⟨T,hT,hpT,hT'⟩ := ht hp'
        refine ⟨S ∪ T,union_subset hs hT,mem_union_left _ hsi,tight_union hn hf hs hT hs' hT',?_⟩
        intro b h h'
        rcases mem_insert.mp h with rfl|h
        · exact hpT.trans subset_union_right
        · exact (ha b h ((hm b).trans_lt h')).trans subset_union_left
      · refine ⟨S,hs,hsi,hs',?_⟩
        intro b h h'
        rcases mem_insert.mp h with rfl|h
        · contradiction
        · exact ha b h ((hm b).trans_lt h')
    · refine ⟨u,hu.nonneg,hu.upper,hu.localize,hu.fits,S,hs,hsi,he,?_⟩
      intro b h h'
      rcases mem_insert.mp h with rfl|h
      · contradiction
      · exact ha b h h'

end Region
end
end Transfer

