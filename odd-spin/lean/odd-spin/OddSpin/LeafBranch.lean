module
public import OddSpin.VaryTest

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Locating the new branch in a fixed tree -/

variable {n i : ℕ} {m : ℝ} {S A : Team} {T U : Shape}

lemma oldCell (he : Agrees n T U) (hs : smallSet n S) (hi : i ∈ S) :
    cell T m S i = cell U m S i := by
  ext j
  simp only [mem_cell]
  exact and_congr_right fun hj => by rw [he i (hs i hi) j (hs j hj)]

lemma newCell (h : Valid (n+1) U) (he : Agrees n T U) (hm : m ≤ 1)
    (hs : smallSet n S) (ha : A ∈ parts T m S) :
    joins n U m A ↔ cell U m S n = A := by
  constructor
  · rintro ⟨i,hi,hf⟩
    have hui := part_sub ha hi
    have hu : A ∈ parts U m S := by
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
      rw [oldCell he hs hl]
      exact Finset.mem_image_of_mem _ hl
    exact (same_cell h S hf).trans ((part_iff h hm
      (fun j hj => Nat.lt_succ_of_lt (hs j hj)) hui).mp ⟨hu,hi⟩).symm
  · intro hA
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
    have hw : l ∈ cell T m S l := by
      rw [oldCell he hs hl]
      exact self h hm hl (fun j hj => Nat.lt_succ_of_lt (hs j hj))
    exact ⟨l,hw,(mem_cell.mp (hA.symm ▸ hw : l ∈ cell U m S n)).2⟩

lemma newParts (h : Valid (n+1) U) (he : Agrees n T U) (hm : m ≤ 1)
    (hs : smallSet n S) :
    parts U m (insert n S) =
      insert (insert n (cell U m S n)) ((parts T m S).erase (cell U m S n)) := by
  have hNew : cell U m (insert n S) n = insert n (cell U m S n) := by
    ext j
    by_cases hj : j = n
    · subst j; simp [h.refl (Nat.lt_succ_self _),hm]
    simp [hj]
  have hOld (i : ℕ) (hi : i ∈ S) (hm' : ¬ m ≤ U n i) :
      cell U m (insert n S) i = cell T m S i := by
    rw [oldCell he hs hi]
    ext j
    by_cases hj : j = n
    · subst j; simp [h.comm i n,hm']
    simp [hj]
  ext A
  rw [Finset.mem_insert,Finset.mem_erase]
  constructor
  · intro hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Or.inl hNew
    by_cases hh : m ≤ U n i
    · exact Or.inl ((same_cell h _ hh).symm.trans hNew)
    right
    rw [hOld i hi hh]
    refine ⟨?_,Finset.mem_image_of_mem _ hi⟩
    intro hh'
    apply hh
    apply (mem_cell.mp (show i ∈ cell U m S n from ?_)).2
    rw [← hh',oldCell he hs hi]
    exact self h hm hi (fun j hj => Nat.lt_succ_of_lt (hs j hj))
  rintro (rfl|⟨hne,hA⟩)
  · rw [← hNew]; exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
  have hh : ¬ m ≤ U n i :=
    fun hh => hne ((oldCell he hs hi).trans (same_cell h S hh).symm)
  exact Finset.mem_image.mpr ⟨i,Finset.mem_insert_of_mem hi,hOld _ hi hh⟩


end
end OddSpin.Layer
