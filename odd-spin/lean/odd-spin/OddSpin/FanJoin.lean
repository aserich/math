module
public import OddSpin.FanMatrix
public import OddSpin.TapeSpins

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Grafting partial samples without changing the branch pattern -/

variable {N n : ℕ} {u m : ℝ} {ms : List ℝ} {T : Shape} {S A B : Team} {W : Teams}

def firstDigit (v : Address N (m::ms)) : Fin N := (v : Fin N × Address N ms).1

def graft (A : Team) (v : Assignment N (m::ms)) (j : Fin N)
    (w : Assignment N ms) : Assignment N (m::ms) :=
  fun i => if i ∈ A then addr m j (w i) else v i

lemma cross_sep (ht : Valid n T) (hm : m≤1) (hs : smallSet n S)
    (ha : A ∈ parts T m S) (hw : W ⊆ parts T m S) (hne : A ∉ W)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ W.biUnion id) : T i j < m := by
  obtain ⟨B,hb,hj⟩ := Finset.mem_biUnion.mp hj
  apply lt_of_not_ge
  intro hij
  have hc := covers ht hm hs
  have he : A = B := ((part_iff ht hm hs (hc.sub _ ha hi)).mp ⟨ha,hi⟩).trans
    ((same_cell ht S hij).trans (((part_iff ht hm hs (hc.sub _ (hw hb) hj)).mp
      ⟨hw hb,hj⟩).symm))
  exact hne (he.symm ▸ hb)

lemma graft_cross {v : Assignment N (m::ms)} {j : Fin N}
    {w : Assignment N ms} (hm : Ladder u (m::ms))
    (har : ∀ i ∈ A, ∀ k ∈ B, T i k < m)
    (hs : ∀ i ∈ B, j ≠ firstDigit (v i)) (hd : Disjoint A B)
    {i k : ℕ} (hi : i ∈ A) (hk : k ∈ B)
    {t : ℝ} (ht : t ∈ m::ms) : t ≤ T i k ↔
      t ≤ fork u (graft A v j w i) (graft A v j w k) := by
  have hmt : m≤t := by
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_rfl
    exact (Ladder.first hm.2 ht).le
  have hka : k ∉ A := fun h => Finset.disjoint_left.mp hd h hk
  simp only [graft,ite_eq_left hi,ite_eq_right hka]
  have hne := hs k hk
  generalize v k = vk at *
  obtain ⟨a,b⟩ := vk
  rw [addr,fork,ite_eq_right (show j≠a from hne)]
  exact iff_of_false ((har _ hi _ hk).trans_le hmt).not_ge (hm.1.trans_le hmt).not_ge

lemma graft_matches {v : Assignment N (m::ms)} {j : Fin N}
    {w : Assignment N ms} (hm : Ladder u (m::ms)) (ht : Valid n T)
    (ha : A ∈ parts T m S) (hd : Disjoint A B)
    (har : ∀ i ∈ A, ∀ k ∈ B, T i k < m)
    (hv : Matches u T B v) (hw : Matches m T A w)
    (hs : ∀ i ∈ B, j ≠ firstDigit (v i)) : Matches u T (A∪B) (graft A v j w) := by
  intro i hi k hk t h
  rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hk with hk|hk
  · simp only [graft,ite_eq_left hi,ite_eq_left hk]
    rw [addr,addr,fork,ite_eq_left rfl]
    rcases List.mem_cons.mp h with rfl|h
    · exact iff_of_true (parts_mem ht ha hi hk) (fork_bounds hm.2 _ _).1
    exact hw i hi k hk _ h
  · exact graft_cross hm har hs hd hi hk h
  · rw [ht.comm i k,fork_comm]
    exact graft_cross hm har hs hd hk hi h
  have hia : i ∉ A := fun ha => Finset.disjoint_left.mp hd ha hi
  have hka : k ∉ A := fun ha => Finset.disjoint_left.mp hd ha hk
  simp only [graft,ite_eq_right hia,ite_eq_right hka]
  exact hv i hi k hk t h


end
end OddSpin.Layer
