module
public import OddSpin.Exchange

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Conditioning on a partition at a cut

The names of the blocks are immaterial. The partition itself is
specified by a list of names b. -/

abbrev Names := ℕ → ℕ

def Pattern (n : ℕ) (m : ℝ) (b : Names) (T : Shape) :=
  ∀ i < n, ∀ j < n, (m ≤ T i j ↔ b i = b j)

variable {T U : Shape} {i j n l : ℕ} {b b' : Names} {m : ℝ}

lemma pat_meas (n : ℕ) (m : ℝ) (b : Names) : MeasurableSet {T | Pattern n m b T} := by
  simp only [Pattern,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  have he : MeasurableSet {T : Shape | m ≤ T i j} := measurableSet_le measurable_const (by fun_prop)
  by_cases h : b i = b j
  · simpa only [h,iff_true] using he
  simp only [h,iff_false]; exact he.compl

lemma Agrees.pattern (h : Agrees n T U) : Pattern n m b T ↔ Pattern n m b U := by
  unfold Pattern
  exact forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h _ hi _ hj]

lemma pattern_cut {σ : ℕ → ℕ} (hb : ∀ i < n, σ i < l)
    (h : ∀ i < n, ∀ j < n, (b i = b j ↔ b' (σ i) = b' (σ j)))
    (hu : Pattern l m b' U) : Pattern n m b (pick n σ U) := by
  intro i hi j hj
  rw [pick_at hi hj,hu _ (hb _ hi) _ (hb _ hj),h _ hi _ hj]

lemma pattern_extend (hT : Valid (n+1) U) (h : Agrees n T U) (hm : m ≤ 1) :
    Pattern (n+1) m b U ↔ Pattern n m b T ∧ ∀ j < n, (m ≤ U n j ↔ b n = b j) := by
  rw [h.pattern]
  constructor
  · intro hu
    exact ⟨fun _ hi _ hj => hu _ (Nat.lt_succ_of_lt hi) _ (Nat.lt_succ_of_lt hj),
      fun _ hj => hu n (by omega) _ (Nat.lt_succ_of_lt hj)⟩
  · rintro ⟨h₁,h₂⟩ i hi j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj
      · exact iff_of_true (hm.trans_eq (hT.refl (by omega)).symm) rfl
      exact h₂ j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj
    · rw [hT.comm,eq_comm (a:=b i)]
      exact h₂ i hi
    exact h₁ _ hi _ hj

lemma pattern_join (hU : Valid (n+1) U) (h : Agrees n T U) (hm : m ≤ 1)
    (hp : Pattern n m b T) (hi : i < n) (he : b n = b i) :
    Pattern (n+1) m b U ↔ m ≤ U n i := by
  rw [pattern_extend hU h hm,and_iff_right hp]
  have hu := h.pattern.mp hp
  refine ⟨fun h => (h i hi).mpr he, fun hh j hj => ?_⟩
  rw [he,← hu _ hi _ hj]
  exact ⟨fun h' => hU.lift (hh.trans_eq (hU.comm _ _)) h',fun h' => hU.lift hh h'⟩

def groups (n : ℕ) (b : Names) := (Finset.range n).image b
def rep (n : ℕ) (b : Names) (v : ℕ) :=
  if h : ∃ i, i < n ∧ b i = v then Nat.find h else 0
lemma rep_ok {v : ℕ} (hv : v ∈ groups n b) : rep n b v < n ∧ b (rep n b v) = v := by
  have h : ∃ i, i < n ∧ b i = v := by simpa [groups] using hv
  rw [rep,dite_eq_left h]
  exact Nat.find_spec h

lemma mem_groups (hi : i<n) (b : Names) : b i ∈ groups n b :=
  Finset.mem_image_of_mem b (Finset.mem_range.mpr hi)

def number (n : ℕ) (b : Names) (v : ℕ) := ∑ i ∈ Finset.range n, yes (b i=v)
lemma pos_number {v : ℕ} (hv : v ∈ groups n b) : 1 ≤ number n b v := by
  have h := rep_ok hv
  have hh : ∀ i ∈ Finset.range n, 0 ≤ yes (b i=v) := by
    intro i _; by_cases hh : b i=v <;> simp [hh]
  simpa only [number,yes_of h.2] using
    (Finset.single_le_sum hh (Finset.mem_range.mpr h.1))

lemma number_sum (n : ℕ) (b : Names) :
    ∑ v ∈ groups n b, number n b v = (n:ℝ) := by
  unfold number
  rw [Finset.sum_comm]
  have h (i : ℕ) (hi : i ∈ Finset.range n) :
      (∑ v ∈ groups n b, yes (b i=v)) = 1 := by
    rw [Finset.sum_eq_single (b i)]
    · simp
    · intro v _ hv; exact no_of hv.symm
    · exact fun hh => (hh (mem_groups (Finset.mem_range.mp hi) b)).elim
  rw [Finset.sum_congr rfl h]; simp

lemma pat_mass (hp : Pattern n m b T) (hi : i < n) :
    ball n T i m = number n b (b i) - m := by
  rw [ball,number]
  exact congrArg (·-m) (Finset.sum_congr rfl fun j hj =>
    congrArg yes (propext (hp _ (Finset.mem_range.mp hj) _ hi)))

def hits (n : ℕ) (m : ℝ) (b : Names) (U : Shape) :=
  ∑ v ∈ groups n b, yes (m ≤ U n (rep n b v))

lemma pattern_new (hU : Valid (n+1) U) (h : Agrees n T U) (hm : m ≤ 1)
    (hp : Pattern n m b T) (he : b n ∉ groups n b) :
    yes (Pattern (n+1) m b U) + hits n m b U = 1 := by
  have hu := h.pattern.mp hp
  have hn : ∀ i < n, b n ≠ b i := fun i hi h' => he (h'.symm ▸ mem_groups hi b)
  by_cases hh : ∃ i < n, m ≤ U n i
  · obtain ⟨i,hi,hh⟩ := hh
    have ha : ¬Pattern (n+1) m b U :=
      fun h' => hn _ hi ((h' n (by omega) i (by omega)).mp hh)
    rw [no_of ha,zero_add,hits,Finset.sum_eq_single_of_mem (b i) (mem_groups hi b)]
    · have hv := rep_ok (mem_groups hi b)
      exact yes_of (hU.lift hh ((hu _ hi _ hv.1).mpr hv.2.symm))
    intro v hv h'
    apply no_of
    intro hl
    have hd := (hu _ (rep_ok hv).1 _ hi).mp (hU.lift (hl.trans_eq (hU.comm _ _)) hh)
    exact h' ((rep_ok hv).2.symm.trans hd)
  push Not at hh
  have hp' := (pattern_extend hU h hm).mpr ⟨hp,
    fun j hj => iff_of_false (not_le.mpr (hh _ hj)) (hn _ hj)⟩
  rw [yes_of hp',hits,Finset.sum_eq_zero,add_zero]
  intro v hv
  exact no_of (not_le.mpr (hh _ (rep_ok hv).1))

end
end OddSpin.Tree
