module
public import OddSpin.SplitLaw

@[expose] public section
open MeasureTheory Filter Set
namespace OddSpin.Tree
noncomputable section

/-! # Attaching a new replica to an ultrametric tree

The leaves are numbered from zero. Heights outside the finite array
are set to zero. Choosing a previous leaf uniformly, the new branch
starts at a uniform height on that line, raised to its time of birth
if necessary. Its length below birth accounts exactly for the atoms
at a multiple split. -/

abbrev Shape := ℕ → ℕ → ℝ

structure Valid (n : ℕ) (T : Shape) : Prop where
  nn : ∀ i j, 0 ≤ T i j
  le : ∀ i j, T i j ≤ 1
  diag : ∀ i, T i i = if i < n then 1 else 0
  comm : ∀ i j, T i j = T j i
  ultra : ∀ i j k, min (T i j) (T j k) ≤ T i k

variable {i j k n : ℕ} {T : Shape} {s t u : ℝ}

lemma Valid.upper (h : Valid n T) (hi : n ≤ i) (j : ℕ) : T i j = 0 := by
  have a := h.ultra i j i
  rw [← h.comm i j,min_self,h.diag,ite_eq_right (not_lt.mpr hi)] at a
  exact le_antisymm a (h.nn _ _)

lemma Valid.lift (h : Valid n T) (h₁ : t ≤ T i j) (h₂ : t ≤ T j k) :
    t ≤ T i k := (le_min h₁ h₂).trans (h.ultra _ _ _)

lemma Valid.refl (h : Valid n T) (hi : i < n) : T i i = 1 := by rw [h.diag,ite_eq_left hi]

lemma Valid.equal (h : Valid n T) (hs : s ≤ T i j) (ht : T i k < s) :
    T j k = T i k := by
  have hv := h.ultra i j k
  rw [h.comm i j] at hs
  exact le_antisymm (le_of_not_gt fun hc =>
    (lt_min (ht.trans_le (hs.trans_eq (h.comm j i))) hc).not_ge hv)
    (h.lift (ht.le.trans hs) le_rfl)

lemma valid_meas (n : ℕ) : MeasurableSet {T | Valid n T} := by
  have he : ∀ T, Valid n T ↔ (∀ i j, 0 ≤ T i j) ∧ (∀ i j, T i j ≤ 1) ∧
      (∀ i, T i i = if i < n then 1 else 0) ∧ (∀ i j, T i j = T j i) ∧
      (∀ i j k, min (T i j) (T j k) ≤ T i k) :=
    fun _ => ⟨fun h => ⟨h.nn,h.le,h.diag,h.comm,h.ultra⟩,
      fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩
  simp_rw [he,ofPred_and,ofPred_forall]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.iInter; intro
  all_goals first | apply measurableSet_le <;> fun_prop | apply measurableSet_eq_fun <;> fun_prop

def born (T : Shape) (i : ℕ) : ℝ := ⨆ j : Fin i, T i j

@[fun_prop] lemma born_meas (i : ℕ) : Measurable (fun T => born T i) := by
  apply Measurable.iSup
  intro j
  fun_prop

lemma Valid.born_mem (h : Valid n T) (i : ℕ) : born T i ∈ Icc (0:ℝ) 1 := by
  by_cases hi : i = 0
  · subst i; simp [born]
  have : Nonempty (Fin i) := ⟨⟨0,Nat.pos_of_ne_zero hi⟩⟩
  exact ⟨(h.nn i 0).trans (le_ciSup (f:=fun j : Fin i => T i j)
    (Set.finite_range _).bddAbove ⟨0,Nat.pos_of_ne_zero hi⟩),ciSup_le fun j => h.le _ _⟩

lemma born_ge (h : j < i) : T i j ≤ born T i :=
  le_ciSup (f:=fun j : Fin i => T i j) (Set.finite_range _).bddAbove ⟨j,h⟩

lemma born_lt (ht : 0 < t) (hh : ∀ j < i, T i j < t) : born T i < t := by
  by_cases hi : i = 0
  · simpa [hi,born] using ht
  have : Nonempty (Fin i) := ⟨⟨0,Nat.pos_of_ne_zero hi⟩⟩
  exact (Finite.ciSup_lt_iff).mpr fun j => hh j j.isLt

def add (T : Shape) (n i : ℕ) (u : ℝ) : Shape :=
  let t := max (born T i) u
  fun j k => if j=n then (if k=n then 1 else min (T i k) t)
    else if k=n then min (T i j) t else T j k

@[fun_prop] lemma add_meas (n i : ℕ) : Measurable (fun x : Shape × ℝ => add x.1 n i x.2) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro k
  by_cases hj : j=n <;> by_cases hk : k=n <;> simp only [add,hj,hk,ite_true,ite_false] <;> fun_prop

lemma add_old (hj : j ≠ n) (hk : k ≠ n) :
    add T n i u j k = T j k := ite_eq_right hj |>.trans (ite_eq_right hk)

lemma add_new (hj : j ≠ n) : add T n i u n j = min (T i j) (max (born T i) u) := by
  simp [add,hj]
lemma add_rev (hj : j ≠ n) : add T n i u j n = min (T i j) (max (born T i) u) := by
  simp [add,hj]

lemma Valid.add_valid (h : Valid n T) (i : ℕ) (hu : u ∈ Icc (0:ℝ) 1) :
    Valid (n+1) (add T n i u) := by
  have ht : max (born T i) u ∈ Icc (0:ℝ) 1 :=
    ⟨hu.1.trans (le_max_right _ _),max_le (h.born_mem i).2 hu.2⟩
  constructor
  · intro j k
    unfold add
    split_ifs <;> first | exact zero_le_one | exact h.nn _ _ | exact le_min (h.nn _ _) ht.1
  · intro j k
    unfold add
    split_ifs <;> first | exact le_rfl | exact h.le _ _ | exact (min_le_left _ _).trans (h.le _ _)
  · intro j
    by_cases hj : j = n
    · simp [hj,add]
    rw [add_old hj hj,h.diag]
    split_ifs <;> first | rfl | omega
  · intro j k
    by_cases hj : j=n <;> by_cases hk : k=n <;> simp only [add,hj,hk,ite_true,ite_false]
    exact h.comm _ _
  · intro j k l
    by_cases hj : j=n <;> by_cases hk : k=n <;> by_cases hl : l=n <;>
      simp only [add,hj,hk,ite_true,ite_false,hl,min_self]
    · exact le_rfl
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans ht.2
    · exact le_min ((min_le_min (min_le_left _ _) le_rfl).trans (h.ultra i k l))
        ((min_le_left _ _).trans (min_le_right _ _))
    · exact min_le_left _ _
    · rw [h.comm i j]
      exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans (h.ultra j i l)
    · rw [h.comm i j,h.comm i k]
      exact le_min ((min_le_min le_rfl (min_le_left _ _)).trans (h.ultra j k i))
        ((min_le_right _ _).trans (min_le_right _ _))
    · exact h.ultra j k l

end
end OddSpin.Tree
