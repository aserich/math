module
public import Robustness.Difference
public import Robustness.Scale

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! An explicit integral competitor, interchanging two objects across a cut. -/

variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I} {B : Finset V}

def flipOrder (B : Finset V) (i j : I) : Orders V I :=
  fun v => if v ∈ B then Equiv.swap i j else Equiv.refl _

def switched (r : V) (B : Finset V) (i j : I) : Tuple V I → ℝ :=
  plan (inverse (flipOrder B i j)) (truth r)

theorem switch_rows (r : V) (B : Finset V) (i j : I) : Rows (switched r B i j) :=
  relabel _ (diagonal_rows r)

theorem switch_eval (w : Tuple V I → ℝ) (r : V) (B : Finset V) (i j : I) :
    value w (switched r B i j) = ∑ k, w (fun v => flipOrder B i j v k) := by
  let σ := flipOrder B i j
  unfold switched
  rw [← value_inv σ]
  unfold σ
  rw [plan_inverse,value,eval_truth]
  rfl

theorem two_terms {f : I → ℝ} (h : i ≠ j) (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    (∑ k, f k) = f i + f j := by
  rw [← sum_subset (subset_univ ({i,j} : Finset I)) (f:=f) ?_,sum_pair h]
  intro k _ hne
  exact hf k (fun e => hne (by simp [e])) (fun e => hne (by simp [e]))

omit [Fintype I] [Fintype V] in
theorem unchanged (B : Finset V) {k : I} (hi : k ≠ i) (hj : k ≠ j) :
    (fun v => flipOrder B i j v k) = MultiView.Many.diag k := by
  funext v
  unfold flipOrder
  split
  · exact Equiv.swap_apply_of_ne_of_ne hi hj
  · rfl

omit [Fintype I] in
theorem off_diagonal (r : V) (hl : B.Nonempty) (hr : B ≠ univ) (h : i ≠ j)
    (k : I) (hk : k = i ∨ k = j) :
    mistake r (fun v => flipOrder B i j v k) = 1 := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ : ∃ y, y ∉ B := not_forall.mp fun h => hr (eq_univ_of_forall h)
  have ne : flipOrder B i j x k ≠ flipOrder B i j y k := by
    rcases hk with rfl|rfl <;> simp [flipOrder,hx,hy,h,h.symm]
  unfold mistake
  rw [ite_eq_right]
  intro e
  exact ne ((congrFun e x).trans (congrFun e y).symm)

theorem switch_distance (r : V) (hl : B.Nonempty) (hr : B ≠ univ) (h : i ≠ j) :
    distance (switched r B i j) (truth r) = 4 := by
  rw [distance_order r (switch_rows _ _ _ _)]
  change 2 * value (mistake r) (switched r B i j) = _
  rw [switch_eval,two_terms h,off_diagonal r hl hr h i (Or.inl rfl),
    off_diagonal r hl hr h j (Or.inr rfl)]
  · norm_num
  · intro k hi hj
    rw [unchanged B hi hj]
    simp [mistake,MultiView.Many.diag]


theorem signed_sum (i j : I) (f : I → I → ℝ) :
    (∑ x, ∑ y, -(diff i j x * diff i j y) * f x y) =
      -f i i + f i j + f j i - f j j := by
  have hd (g : I → ℝ) : ∑ x, diff i j x * g x = g i - g j := by
    simp [diff,sub_mul,ite_mul,sum_sub_distrib]
  have h (x : I) :
      ∑ y, -(diff i j x * diff i j y) * f x y = -(diff i j x * (f x i-f x j)) := by
    rw [← hd (f x),Finset.mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [h,sum_neg_distrib,hd (fun x => f x i - f x j)]
  ring

theorem swap_statistic (r : V) (S : Tables V I) (A : Edge V → ℝ) (B : Finset V)
    (h : i ≠ j) :
    statistic S A (swapCoeff B i j) =
      2 * boundary A B - (value (weight S) (truth r) -
        value (weight S) (switched r B i j)) := by
  rw [switch_eval,value,eval_truth,← sum_sub_distrib,two_terms h]
  · unfold statistic boundary
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    unfold weight
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    have se := signed_sum i j (fun x y => S (p,x,y) - center A (p,x,y))
    by_cases ha : p.val.1 ∈ B <;> by_cases hb : p.val.2 ∈ B <;>
      simp only [swapCoeff,ha,hb,flipOrder,entry,MultiView.Many.diag,ite_true,ite_false,
        not_true_eq_false,not_false_eq_true,and_false,false_and,true_and,or_true,or_false,
        Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply] <;>
      simp only [center,h,h.symm,ite_true,ite_false] at se ⊢
    all_goals simp at se ⊢
    all_goals linarith only [se]
  · intro k hi hj
    rw [unchanged B hi hj,sub_self]

end
end RowLP.Stability

