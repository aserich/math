module

public import RowLP.Incidence

@[expose] public section

/-! Cut counting without integrality. For an object the number of blocks
per moved unit of mass can be a noninteger, even below two. -/

namespace RowLP
open Finset hiding diag
open MultiView.Many
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def crossing (e : Tuple V I) (g : Edge V → ℝ) :=
  ∑ p : Edge V, if e p.val.1 ≠ e p.val.2 then g p else 0

omit [Fintype I] in
theorem cross_twice (e : Tuple V I) (A : Edge V → ℝ) :
    ∑ i ∈ objects e, boundary A (group e i) = 2 * crossing e A := by
  unfold boundary crossing
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [mem_group]
  by_cases he : e p.val.1 = e p.val.2
  · simp [he]
  have h (i : I) :
      (if e p.val.1 = i ∧ ¬ e p.val.2 = i ∨ e p.val.2 = i ∧ ¬ e p.val.1 = i then A p else 0) =
      (if e p.val.1 = i then A p else 0) + (if e p.val.2 = i then A p else 0) := by
    split_ifs <;> grind
  simp_rw [h]
  simp only [sum_add_distrib, sum_ite_eq, occurs,ite_true,ite_eq_left (show e p.val.1 ≠ e p.val.2 from he),two_mul]

omit [Fintype I] [LinearOrder V] in
theorem proper {e : Tuple V I} {a : V} (he : e ≠ diag (e a)) {i : I} (hi : i ∈ objects e) :
    (group e i).Nonempty ∧ group e i ≠ univ := by
  obtain ⟨v,hv⟩ := (mem_objects e i).mp hi
  refine ⟨⟨v, (mem_group _ _ _).mpr hv⟩,fun h => he ?_⟩
  have hh := group_all.mp h
  rw [hh]
  rfl

omit [Fintype I] in
theorem crossing_ge {A : Edge V → ℝ} {L δ : ℝ} (hs : Signal A L δ)
    {e : Tuple V I} {a : V} (he : e ≠ diag (e a)) :
    2*(objects e).card*(L+δ) ≤ crossing e A := by
  have h := sum_le_sum (s := objects e) fun i hi => hs (group e i)
    (proper he hi).1 (proper he hi).2
  rw [sum_const,nsmul_eq_mul,cross_twice] at h
  linarith only [h]

variable (a : V) {z : Tuple V I → ℝ}

/-- Oriented lost mass. Reversing the edge gives the same number. -/
def lost (a : V) (z : Tuple V I → ℝ) (i : I) (p : Edge V) :=
  ∑ e, if e p.val.1 = i ∧ e p.val.2 ≠ i then moved a z e else 0

def loss (a : V) (z : Tuple V I → ℝ) (i : I) (g : Edge V → ℝ) :=
  ∑ p, lost a z i p * g p

theorem Rows.lost_bounds (hz : Rows z) (i : I) (p : Edge V) :
    0 ≤ lost a z i p ∧ lost a z i p ≤ missing z i := by
  constructor
  · exact sum_nonneg fun e _ => by split; exact hz.moved_nn a e; exact le_rfl
  rw [← hz.row_identity a p.val.1]
  apply sum_le_sum
  intro e _
  by_cases h : e p.val.1 = i
  · simp only [h,ite_true,true_and]
    split
    · exact le_rfl
    · exact hz.moved_nn a e
  · simp [h]

theorem Rows.boundary_eq (hz : Rows z) (i : I) (g : Edge V → ℝ) :
    ∑ e, moved a z e * boundary g (group e i) = 2 * loss a z i g := by
  simp only [boundary,mem_group,mul_sum,loss]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hh (e : Tuple V I) :
      moved a z e * (if e p.val.1 = i ∧ ¬e p.val.2 = i ∨ e p.val.2 = i ∧ ¬e p.val.1 = i
        then g p else 0) =
      (2 * (if e p.val.1 = i ∧ e p.val.2 ≠ i then moved a z e else 0) -
        (if e p.val.1 = i then moved a z e else 0) +
        (if e p.val.2 = i then moved a z e else 0)) * g p := by
    by_cases h : e p.val.1 = i <;> by_cases t : e p.val.2 = i <;>
      simp only [ne_eq,h,t,and_true,and_false,not_true_eq_false,not_false_eq_true,
        or_true,or_false,ite_true,ite_false] <;> ring
  simp_rw [hh]
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,
    hz.row_identity a p.val.1,hz.row_identity a p.val.2,sub_add_cancel,mul_assoc]
  rfl

theorem Rows.loss_ge (hz : Rows z) {A : Edge V → ℝ} {L δ : ℝ} (hs : Signal A L δ)
    (i : I) : 2 * usage a z i * (L+δ) ≤ loss a z i A := by
  have h : ∑ e, (if i ∈ objects e then moved a z e else 0) * (4*(L+δ)) ≤
      ∑ e, moved a z e * boundary A (group e i) := by
    apply sum_le_sum
    intro e _
    by_cases h0 : moved a z e = 0
    · simp [h0]
    by_cases hi : i ∈ objects e
    · obtain ⟨hp,hp'⟩ := proper (active a e h0) hi
      rw [ite_eq_left hi]
      exact mul_le_mul_of_nonneg_left (hs _ hp hp') (hz.moved_nn a e)
    have hnil : group e i = ∅ := by
      ext v
      simp only [mem_group, notMem_empty, iff_false]
      exact fun h' => hi ((mem_objects e i).mpr ⟨v,h'⟩)
    simp [hi,hnil,boundary]
  rw [← sum_mul,hz.boundary_eq] at h
  unfold usage
  linarith only [h]

end
end RowLP
