module

public import MultiView.ManyScores

@[expose] public section

/-!
A finite LP for any fixed number of lists. Each candidate tuple has
a local distribution on partitions of the views. Its block probabilities
must agree with the masses of the LP tuples. No constraint knows the labels.
-/

namespace MultiView.Many
open Finset
noncomputable section

abbrev Tuple (V I : Type*) := V → I

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def diag (i : I) : Tuple V I := fun _ => i

def agreement (y e : Tuple V I) : Finset V := univ.filter (fun b => e b = y b)

def group (e : Tuple V I) (i : I) := agreement (diag i) e

omit [LinearOrder V] [Fintype I] in
@[simp] theorem mem_group (e : Tuple V I) (i : I) (v : V) : v ∈ group e i ↔ e v = i := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [LinearOrder V] [Fintype I] in
@[simp] theorem mem_agreement (e y : Tuple V I) (v : V) :
    v ∈ agreement y e ↔ e v = y v := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [LinearOrder V] [Fintype I] in
theorem group_all {e : Tuple V I} {i : I} : group e i = univ ↔ e = diag i := by
  rw [eq_univ_iff_forall]
  simp [funext_iff, diag]

structure Mixture (z : Tuple V I → ℝ) (y : Tuple V I) (π : Part V → ℝ) : Prop where
  nonneg : ∀ P, 0 ≤ π P
  total : ∑ P, π P = 1
  valid : ∀ P, π P ≠ 0 → Split P
  blocks : ∀ B : Finset V, B.Nonempty →
    (∑ e, if agreement y e = B then z e else 0) =
      ∑ P, if B ∈ P then π P else 0

structure Feasible (z : Tuple V I → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ z e
  rows : ∀ a i, (∑ e, if e a = i then z e else 0) = 1
  mixtures : ∀ y, ∃ π, Mixture z y π

/-- This is used to evaluate recovery after the proof relabels all lists. -/
def truth (a : V) (e : Tuple V I) : ℝ := if e = diag (e a) then 1 else 0

theorem eval_truth (a : V) (f : Tuple V I → ℝ) :
    ∑ e, truth a e * f e = ∑ i, f (diag i) := by
  have he (e : Tuple V I) : truth a e = ∑ i, if e = diag i then (1:ℝ) else 0 := by
    rw [sum_eq_single_of_mem (e a) (mem_univ _)]
    · rfl
    · intro i _ hi
      split
      · next h => exact (hi (congrFun h a).symm).elim
      · rfl
  simp_rw [he, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def partition (y : Tuple V I) : Part V :=
  (univ.image (group y)).erase ∅

theorem mem_partition (y : Tuple V I) (B : Finset V) :
    B ∈ partition y ↔ B.Nonempty ∧ ∃ i, group y i = B := by
  simp [partition, nonempty_iff_ne_empty]

theorem split_partition (y : Tuple V I) : Split (partition y) := by
  refine ⟨fun B hb => ((mem_partition y B).mp hb).1, ?_, ?_⟩
  · intro a
    have he : a ∈ group y (y a) := (mem_group _ _ _).mpr rfl
    exact ⟨_, (mem_partition _ _).mpr ⟨⟨a,he⟩,y a,rfl⟩, he⟩
  · intro B hB C hC a hb hc
    obtain ⟨_,i,rfl⟩ := (mem_partition _ _).mp hB
    obtain ⟨_,j,rfl⟩ := (mem_partition _ _).mp hC
    exact congrArg (group y) (((mem_group _ _ _).mp hb).symm.trans ((mem_group _ _ _).mp hc))

theorem truth_feasible (a : V) : Feasible (truth a (V := V) (I := I)) := by
  refine ⟨fun e => by unfold truth; split <;> simp, ?_, ?_⟩
  · intro b i
    have h := eval_truth a (fun e : Tuple V I => if e b = i then 1 else 0)
    simp only [diag, mul_ite, mul_one, mul_zero] at h
    rw [h, sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hj
      simp [hj]
  · intro y
    let P := partition y
    refine ⟨fun Q => if Q = P then 1 else 0, fun _ => by split <;> simp, by simp, ?_, ?_⟩
    · intro Q hn
      by_cases h : Q = P
      · subst Q
        exact split_partition y
      · simp [h] at hn
    · intro B hB
      have he : (∑ e, if agreement y e = B then truth a e else 0) =
          ∑ i, if group y i = B then (1:ℝ) else 0 := by
        have ha (i : I) : agreement y (diag i) = group y i := by
          ext b
          simp [diag,eq_comm]
        simpa [mul_ite, ha] using eval_truth a (fun e => if agreement y e = B then 1 else 0)
      rw [he, sum_eq_single_of_mem P (mem_univ _)]
      · split
        · next hb =>
          obtain ⟨_,i,hi⟩ := (mem_partition _ _).mp hb
          rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi, ite_eq_left rfl]
          intro j _ hj
          apply ite_eq_right
          intro he'
          obtain ⟨v,hv⟩ := hB
          have h1 : v ∈ group y i := hi.symm ▸ hv
          have h2 : v ∈ group y j := he'.symm ▸ hv
          exact hj (((mem_group _ _ _).mp h2).symm.trans ((mem_group _ _ _).mp h1))
        · next hb =>
          exact sum_eq_zero fun i _ => ite_eq_right (fun hi => hb
            ((mem_partition _ _).mpr ⟨hB,i,hi⟩))
      · intro Q _ hn
        simp [hn]


variable {z : Tuple V I → ℝ} {y : Tuple V I} {π : Part V → ℝ}

theorem Mixture.integrate (h : Mixture z y π) (F : Finset V → ℝ) (h0 : F ∅ = 0) :
    ∑ e, z e * F (agreement y e) = ∑ P, π P * ∑ B ∈ P, F B := by
  calc
    _ = ∑ B, (∑ e, if agreement y e = B then z e else 0) * F B := by
      simp_rw [sum_mul]
      rw [sum_comm (s := (univ : Finset (Finset V)))]
      simp [ite_mul]
    _ = ∑ B, (∑ P, if B ∈ P then π P else 0) * F B := by
      apply sum_congr rfl
      intro B _
      rcases B.eq_empty_or_nonempty with he|hn
      · simp [he, h0]
      · rw [h.blocks B hn]
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      simp [ite_mul, mul_sum]

theorem Mixture.bound (h : Mixture z y π) (F : Finset V → ℝ) (h0 : F ∅ = 0)
    (T : ℝ) (hb : ∀ P : Part V, Split P → ∑ B ∈ P, F B ≤ T) :
    ∑ e, z e * F (agreement y e) ≤ T := by
  rw [h.integrate F h0]
  calc
    _ ≤ ∑ P, π P * T := by
      apply sum_le_sum
      intro P _
      by_cases hn : π P = 0
      · simp [hn]
      · exact mul_le_mul_of_nonneg_left (hb P (h.valid P hn)) (h.nonneg P)
    _ = _ := by rw [← sum_mul, h.total, one_mul]

def mistake (a : V) (e : Tuple V I) : ℝ := if e = diag (e a) then 0 else 1

def wrong (a : V) (z : Tuple V I → ℝ) : ℝ := ∑ e, z e * mistake a e

theorem Feasible.strict (hz : Feasible z) (a : V) (hne : z ≠ truth a) :
    0 < wrong a z := by
  by_contra! h
  have zero (e : Tuple V I) (he : e ≠ diag (e a)) : z e = 0 := by
    have hh (f : Tuple V I) (_ : f ∈ univ) : 0 ≤ z f * mistake a f := by
      unfold mistake
      split <;> simp [hz.nonneg]
    have hv := (single_le_sum hh (mem_univ e)).trans h
    rw [mistake, ite_eq_right he, mul_one] at hv
    exact le_antisymm hv (hz.nonneg _)
  apply hne
  funext e
  unfold truth
  split
  · next he =>
    have hb := hz.rows a (e a)
    rw [sum_eq_single_of_mem e (mem_univ _)] at hb
    · simpa using hb
    · intro f _ hf
      split
      · next hfa => exact zero f fun h' => hf (h'.trans ((congrArg diag hfa).trans he.symm))
      · rfl
  · next he => exact zero e he

end
end MultiView.Many
