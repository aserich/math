module
public import Bethe.ContinuityCuts

@[expose] public section
namespace Bethe.Tree.Ball
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {D : Set ℝ} {P Q : Paint} {A : Finset ℝ} {s : Set ℝ}

/-- Closure of threshold observations away from a countable exceptional
set under coarsening and pointwise eventual agreement. -/
inductive Generated (D : Set ℝ) : Paint → Prop where
  | cuts (A : Finset ℝ) (ha : ∀ t ∈ A, t ∉ D) : Generated D (thresholds A)
  | coarser {P Q : Paint} (h : Generated D P) (he : ∀ x y, colored P x y → colored Q x y) :
      Generated D Q
  | lim (P : ℕ → Paint) (Q : Paint) (hs : ∀ n, Generated D (P n))
      (he : ∀ x, ∀ᶠ n in atTop, (P n).mark x = Q.mark x) : Generated D Q

theorem colored_join {x y : ℝ} :
    colored (P.join Q) x y ↔ colored P x y ∧ colored Q x y := by
  simp [colored,Paint.join,number_inj.eq_iff]

theorem Generated.join_cuts (h : Generated D Q) (ha : ∀ t ∈ A, t ∉ D) :
    Generated D ((thresholds A).join Q) := by
  induction h with
  | cuts B hb =>
    refine (Generated.cuts (A ∪ B) (fun t ht =>
      (mem_union.mp ht).elim (ha t) (hb t))).coarser ?_
    intro x y he
    rw [colored_join,same_thresholds,same_thresholds]
    rw [same_thresholds] at he
    exact ⟨fun t ht => he _ (mem_union_left _ ht),fun t ht => he _ (mem_union_right _ ht)⟩
  | coarser _ he ih =>
    refine ih.coarser (fun x y h' => ?_)
    exact colored_join.mpr ⟨(colored_join.mp h').1,he x y (colored_join.mp h').2⟩
  | lim P Q _ he ih =>
    refine Generated.lim (fun n => (thresholds A).join (P n)) _ ih ?_
    intro x
    filter_upwards [he x] with n hn
    simp [Paint.join,hn]

theorem Generated.join (hp : Generated D P) (hq : Generated D Q) : Generated D (P.join Q) := by
  induction hp with
  | cuts A ha => exact hq.join_cuts ha
  | coarser _ he ih =>
    refine ih.coarser (fun x y h' => ?_)
    exact colored_join.mpr ⟨he x y (colored_join.mp h').1,(colored_join.mp h').2⟩
  | lim R S _ he ih =>
    refine Generated.lim (fun n => (R n).join Q) _ ih ?_
    intro x
    filter_upwards [he x] with n hn
    simp [Paint.join,hn]

theorem Generated.combine {I : Type} (P : I → Paint) (h : ∀ i, Generated D (P i))
    (s : Finset I) : ∃ Q, Generated D Q ∧
      ∀ x y, colored Q x y → ∀ i ∈ s, colored (P i) x y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.cuts ∅ (by simp),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q,hQ,hq⟩ := ih
    refine ⟨_,(h i).join hQ,fun x y e j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact (colored_join.mp e).1
    exact hq _ _ (colored_join.mp e).2 _ hj

def binary (hs : MeasurableSet s) : Paint where
  mark x := if x ∈ s then 1 else 0
  meas := Measurable.ite hs measurable_const measurable_const
  small := (Set.finite_singleton 0).insert 1 |>.subset (by
    rintro _ ⟨x,rfl⟩;dsimp only;split <;> simp)

theorem colored_binary (hs : MeasurableSet s) (x y : ℝ) :
    colored (binary hs) x y ↔ (x ∈ s ↔ y ∈ s) := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [colored,binary,hx,hy]

theorem exists_cut (hd : D.Countable) {x y : ℝ} (h : x < y) : ∃ t ∉ D, x < t ∧ t < y := by
  by_contra! h'
  have hs : Set.Ioo x y ⊆ D := fun t ht => by_contradiction fun e => not_le.mpr ht.2 (h' t e ht.1)
  have he := (hd.mono hs).measure_zero volume
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at he
  exact not_lt.mpr he (sub_pos.mpr h)

end
end Bethe.Tree.Ball
