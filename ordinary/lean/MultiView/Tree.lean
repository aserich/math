module

public import MultiView.Layers

@[expose] public section

/-!
The bounded tree argument for finite matching problems. Evidence items are
identified by P, objects by I and candidate tuples by E. A child is allowed
to share rows with its parent. They must avoid counting an identical item
of evidence at their linking object.
-/

namespace MultiView
open Finset
noncomputable section

variable {E I P : Type*} [Fintype E] [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P]

/-- Maximum over an optional choice. Skipping the choice contributes zero. -/
def best (h : E → ℝ) (ok : E → Prop) : ℝ := by
  classical
  exact (insert 0 ((univ.filter ok).image h)).max' (by simp)

theorem best_nonneg (h : E → ℝ) (ok : E → Prop) : 0 ≤ best h ok := by
  classical
  exact le_max' _ _ (mem_insert_self _ _)

theorem le_best (h : E → ℝ) {ok : E → Prop} {e : E} (he : ok e) : h e ≤ best h ok := by
  classical
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)

theorem best_cases (h : E → ℝ) (ok : E → Prop) :
    best h ok = 0 ∨ ∃ e, ok e ∧ h e = best h ok := by
  classical
  have hmem : best h ok ∈ insert 0 ((univ.filter ok).image h) := max'_mem _ _
  simpa only [mem_insert, mem_image, mem_filter, mem_univ, true_and] using hmem

theorem best_mono (h : E → ℝ) {ok ok' : E → Prop}
    (hsub : ∀ e, ok e → ok' e) : best h ok ≤ best h ok' := by
  rcases best_cases h ok with he | ⟨e, he, hval⟩
  · rw [he]
    exact best_nonneg _ _
  · rw [← hval]
    exact le_best h (hsub e he)

structure Arena (I E P : Type*) [DecidableEq I] where
  anchor : E → I
  others : E → Finset I
  items : E → Finset P
  ends : P → Finset I
  fan : ℕ
  width : ∀ e, (others e).card ≤ fan
  inhabitedEnds : ∀ p, (ends p).Nonempty
  covers : ∀ e p, p ∈ items e → ends p ⊆ insert (anchor e) (others e)

namespace Arena
variable (D : Arena I E P) (w : P → ℝ) (c : I → ℝ)

/-- Every item incident to the linking object must be new at the child. -/
def compatible (e : E) (i : I) (f : E) : Prop :=
  D.anchor f = i ∧ ∀ p ∈ D.items e, i ∈ D.ends p → p ∉ D.items f

def offer (h : E → ℝ) (e : E) (i : I) := best h (D.compatible e i)

/-- Tree value at depth t. Each non-anchor can sponsor at most one child. -/
def value : ℕ → E → ℝ
  | 0, _ => 0
  | t+1, e => (∑ p ∈ D.items e, w p) +
    ∑ i ∈ D.others e, (D.offer (value t) e i - c i)

/-- Counts of all object budgets and evidence items used in a finite tree.
    Extra room is available for a parent's item if the root does not use it. -/
structure Counts (i : I) (mask : Finset P) (profit : ℝ) (N : ℕ) where
  v : I → ℕ
  m : P → ℕ
  size : (∑ j, v j) ≤ N
  covers : ∀ p j, j ∈ D.ends p → m p ≤ v j
  room : ∀ p, i ∈ D.ends p → p ∉ mask → m p < v i
  cost : profit + ∑ j, (v j : ℝ) * c j ≤ c i + ∑ p, (m p : ℝ) * w p

omit [Fintype E] [DecidableEq P] in
theorem blank (i : I) (mask : Finset P) {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (D.Counts w c i mask 0 N) := by
  refine ⟨⟨fun j => if j = i then 1 else 0, fun _ => 0, ?_, ?_, ?_, ?_⟩⟩
  · simpa
  · intro p j _
    exact Nat.zero_le _
  · intro p _ _
    simp
  · simp [ite_mul]

omit [Fintype I] [DecidableEq I] in
/-- Integer mass splits additively even though the same item can recur. -/
private theorem split_cost {X : Type*} [Fintype X]
    (a : X → ℝ) (r : X → ℕ) (s : Finset I) (u : I → X → ℕ) :
    (∑ x, ((r x + ∑ i ∈ s, u i x : ℕ) : ℝ) * a x) =
      (∑ x, (r x : ℝ)*a x) + ∑ i ∈ s, ∑ x, (u i x : ℝ)*a x := by
  simp only [Nat.cast_add, Nat.cast_sum, add_mul, sum_add_distrib, sum_mul]
  rw [sum_comm (s := s)]

omit [Fintype I] in
/-- Strict slack at one child suffices to add one occurrence at the parent. -/
private theorem extra_at {s : Finset I} (m n : I → ℕ) {j : I} (hj : j ∈ s)
    (hle : ∀ i, m i ≤ n i) (hlt : m j < n j) :
    1 + ∑ i ∈ s, m i ≤ ∑ i ∈ s, n i := by
  have ha := sum_le_sum (s := s) (f := fun i => (if i = j then 1 else 0) + m i)
    (g := n) (by
      intro i _
      by_cases h : i = j
      · subst i
        simp only [ite_true, Nat.add_comm]
        omega
      · simp [h, hle i])
  simpa [sum_add_distrib, hj] using ha

omit [Fintype E] in
/-- Glue a whole level. A missing child is represented by a blank tree. -/
theorem glue (e : E) (N : ℕ) (hN : 1 ≤ N) (h : I → ℝ)
    (cs : ∀ i, D.Counts w c i (univ \ D.items e) (h i) N) :
    Nonempty (D.Counts w c (D.anchor e) (D.items e)
      ((∑ p ∈ D.items e, w p) + ∑ i ∈ D.others e, (h i - c i)) ((D.fan + 1) * N)) := by
  let s := D.others e
  let v := fun j => (if j = D.anchor e then 1 else 0) + ∑ i ∈ s, (cs i).v j
  let m := fun p => (if p ∈ D.items e then 1 else 0) + ∑ i ∈ s, (cs i).m p
  refine ⟨⟨v, m, ?_, ?_, ?_, ?_⟩⟩
  · simp only [v, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [sum_comm (s := (univ : Finset I)), add_mul, one_mul, Nat.add_comm (D.fan * N)]
    refine Nat.add_le_add hN ?_
    calc
      _ ≤ ∑ _i ∈ s, N := sum_le_sum fun i _ => (cs i).size
      _ = s.card * N := by simp
      _ ≤ D.fan * N := Nat.mul_le_mul_right _ (D.width e)
  · intro p j hj
    have each (i : I) := (cs i).covers p j hj
    have all := sum_le_sum (s := s) fun i _ => each i
    unfold m v
    by_cases hp : p ∈ D.items e
    · rw [ite_eq_left hp]
      rcases mem_insert.mp (D.covers e p hp hj) with he | hother
      · rw [ite_eq_left he]
        exact Nat.add_le_add_left all _
      · have hroom := (cs j).room p hj (by simp [hp])
        exact le_trans (extra_at _ _ (s := s) hother each hroom) (Nat.le_add_left _ _)
    · rw [ite_eq_right hp, zero_add]
      exact le_trans all (Nat.le_add_left _ _)
  · intro p hj hp
    have all := sum_le_sum (s := s) fun i _ => (cs i).covers p (D.anchor e) hj
    simp only [v, m, ite_true, ite_eq_right hp, zero_add]
    omega
  · unfold v m
    rw [split_cost c (fun j => if j = D.anchor e then 1 else 0) s (fun i => (cs i).v),
        split_cost w (fun p => if p ∈ D.items e then 1 else 0) s (fun i => (cs i).m)]
    have hc := sum_le_sum (s := s) fun i _ => (cs i).cost
    have hmc : (∑ j, ((if j = D.anchor e then 1 else 0 : ℕ) : ℝ)*c j) = c (D.anchor e) := by
      simp [ite_mul]
    have hmw : (∑ p, ((if p ∈ D.items e then 1 else 0 : ℕ) : ℝ)*w p) = ∑ p ∈ D.items e, w p := by
      simp [ite_mul]
    rw [hmc, hmw, sum_sub_distrib]
    simp only [sum_add_distrib] at hc
    unfold s at *
    linarith

/-- Build counts recursively for a maximizing tree, including repeated nodes. -/
theorem value_counts (t : ℕ) (e : E) :
    Nonempty (D.Counts w c (D.anchor e) (D.items e)
      (D.value w c t e) ((D.fan+1)^t)) := by
  induction t generalizing e with
  | zero =>
    rw [value, pow_zero]
    exact blank _ _ _ _ _ le_rfl
  | succ t ih =>
    have hN : 1 ≤ (D.fan+1)^t := Nat.one_le_pow t _ (Nat.succ_pos _)
    let h := fun i => D.offer (D.value w c t) e i
    have child : ∀ i, Nonempty (D.Counts w c i (univ \ D.items e) (h i) ((D.fan+1)^t)) := by
      intro i
      unfold h offer
      rcases best_cases (D.value w c t) (D.compatible e i) with hb | ⟨f, ⟨hf, compat⟩, hb⟩
      · rw [hb]
        exact blank _ _ _ _ _ hN
      · rw [← hb]
        subst i
        obtain ⟨cf⟩ := ih f
        refine ⟨⟨cf.v, cf.m, cf.size, cf.covers, ?_, cf.cost⟩⟩
        intro p hp hm
        apply cf.room p hp
        apply compat p _ hp
        by_contra hnp
        exact hm (mem_sdiff.mpr ⟨mem_univ _, hnp⟩)
    rw [value, pow_succ']
    exact D.glue w c e _ hN h (fun i => Classical.choice (child i))

/-- A local budget on distinct evidence controls arbitrary repetitions
in a tree of depth t. The tree is only a proof device. -/
theorem value_le {M : ℕ} (hw : ∀ p, 0 ≤ w p)
    (hb : LocalBudget D.ends w c M) (t : ℕ) (size : (D.fan+1)^t ≤ M) (e : E) :
    D.value w c t e ≤ c (D.anchor e) := by
  obtain ⟨ct⟩ := D.value_counts w c t e
  have h := hb.layers hw D.inhabitedEnds ct.v ct.m (le_trans ct.size size) ct.covers
  linarith [ct.cost]

end Arena
end
end MultiView
