module

public import RowLP.Transfer
public import MultiView.ManyAssignment

@[expose] public section

/-! The feasible set consists solely of nonnegativity and unit row sums.
The quantities below it are all used after restoring the planted order. -/

namespace RowLP
open Finset hiding diag
open MultiView.Many
noncomputable section
variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

structure Rows (z : Tuple V I → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ z e
  rows : ∀ v i, (∑ e, if e v = i then z e else 0) = 1

theorem diagonal_rows (a : V) : Rows (truth a (I := I)) :=
  ⟨(truth_feasible a).nonneg,(truth_feasible a).rows⟩

def objects (e : Tuple V I) := univ.image e

omit [Fintype I] [LinearOrder V] in
@[simp] theorem mem_objects (e : Tuple V I) (i : I) :
    i ∈ objects e ↔ ∃ v, e v = i := by simp [objects]

omit [Fintype I] [LinearOrder V] in
theorem occurs (e : Tuple V I) (v : V) : e v ∈ objects e := (mem_objects e _).mpr ⟨v,rfl⟩

omit [Fintype I] [LinearOrder V] in
theorem width (e : Tuple V I) : (objects e).card ≤ Fintype.card V :=
  card_image_le.trans card_univ.le

variable (a : V) {z : Tuple V I → ℝ}

def moved (a : V) (z : Tuple V I → ℝ) (e : Tuple V I) := z e * mistake a e

def missing (z : Tuple V I → ℝ) (i : I) := 1 - z (diag i)

def usage (a : V) (z : Tuple V I → ℝ) (i : I) :=
  ∑ e, if i ∈ objects e then moved a z e else 0

omit [Fintype I] [LinearOrder V] in
theorem active (e : Tuple V I) (he : moved a z e ≠ 0) : e ≠ diag (e a) := by
  intro h
  rw [moved,mistake,ite_eq_left h,mul_zero] at he
  exact he rfl

omit [Fintype I] [LinearOrder V] in
theorem several (e : Tuple V I) (he : e ≠ diag (e a)) : 2 ≤ (objects e).card := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp he
  exact one_lt_card.mpr ⟨_,occurs e b,_,occurs e a,hb⟩

theorem Rows.moved_nn (hz : Rows z) (e : Tuple V I) : 0 ≤ moved a z e := by
  unfold moved mistake
  split <;> simp [hz.nonneg]

theorem Rows.row_identity (hz : Rows z) (v : V) (i : I) :
    (∑ e, if e v = i then moved a z e else 0) = missing z i := by
  rw [missing,← hz.rows v i]
  have h (e : Tuple V I) :
      (if e v = i then z e else 0) - (if e v = i then moved a z e else 0) =
      if e = diag i then z (diag i) else 0 := by
    by_cases he : e = diag i
    · subst e; simp [moved,mistake,diag]
    by_cases hi : e v = i
    · have hn : e ≠ diag (e a) := by
        intro eq
        have h1 : e a = i := (congrFun eq v).symm.trans hi
        exact he (eq.trans (congrArg diag h1))
      simp [hi,moved,mistake,hn,he]
    · simp [hi,he]
  have hs := sum_congr (s₁ := univ) rfl (fun e _ => h e)
  rw [sum_sub_distrib] at hs
  simp only [sum_ite_eq', mem_univ, ite_true] at hs
  linarith only [hs]

include a in
theorem Rows.missing_nn (hz : Rows z) (i : I) : 0 ≤ missing z i := by
  rw [← hz.row_identity a a]
  exact sum_nonneg fun e _ => by split; exact hz.moved_nn a e; exact le_rfl

theorem Rows.usage_lo (hz : Rows z) (i : I) : missing z i ≤ usage a z i := by
  rw [← hz.row_identity a a,usage]
  apply sum_le_sum
  intro e _
  by_cases he : e a = i
  · rw [ite_eq_left he,ite_eq_left ((mem_objects e i).mpr ⟨a,he⟩)]
  rw [ite_eq_right he]
  split
  · exact hz.moved_nn a e
  · exact le_rfl

theorem Rows.usage_hi (hz : Rows z) (i : I) :
    usage a z i ≤ (Fintype.card V:ℝ) * missing z i := by
  have h : (Fintype.card V:ℝ)*missing z i = ∑ v : V, ∑ e, if e v = i then moved a z e else 0 := by
    simp [hz.row_identity a]
  rw [h,sum_comm]
  refine sum_le_sum fun e _ => ?_
  have hn (v : V) (_ : v ∈ univ) : 0 ≤ if e v = i then moved a z e else 0 := by
    split; exact hz.moved_nn a e; exact le_rfl
  split
  · next he =>
    obtain ⟨v,hv⟩ := (mem_objects e i).mp he
    simpa only [ite_eq_left hv] using single_le_sum hn (mem_univ v)
  · exact sum_nonneg hn

theorem Rows.total_missing (hz : Rows z) : ∑ i, missing z i = wrong a z := by
  simp_rw [← hz.row_identity a a]
  rw [sum_comm]
  simp [moved,wrong]

theorem Rows.strict (hz : Rows z) (hne : z ≠ truth a) :
    0 < wrong a z := by
  by_contra! h
  have zero (e : Tuple V I) (he : e ≠ diag (e a)) : z e = 0 := by
    have hv := (single_le_sum (s := univ) (f := moved a z)
      (fun f _ => hz.moved_nn a f) (mem_univ e)).trans h
    rw [moved,mistake,ite_eq_right he,mul_one] at hv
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
end RowLP
