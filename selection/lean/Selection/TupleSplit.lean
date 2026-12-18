module
public import Selection.Arity

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {m n k : ℕ}

abbrev Links (n k : ℕ) := Fin k → Fin n

def skip (w : Links n k) : Links (n+1) k := Fin.succ ∘ w
def star (j : Fin k) (w : Links n k) : Links (n+1) k := Function.update (skip w) j 0

theorem skip_cons (i : Fin n) (w : Links n k) :
    skip (Fin.cons i w) = Fin.cons i.succ (skip w) := by
  ext j
  cases j using Fin.cases <;> simp [skip]

theorem star_zero (i : Fin n) (w : Links n k) :
    star 0 (Fin.cons i w) = Fin.cons 0 (skip w) := by
  rw [star,skip_cons,Fin.update_cons_zero]

theorem star_succ (j : Fin k) (i : Fin n) (w : Links n k) :
    star j.succ (Fin.cons i w) = Fin.cons i.succ (star j w) := by
  rw [star,skip_cons,← Fin.cons_update]
  rfl

theorem sum_links (F : Links n (k+1) → ℝ) :
    ∑ w, F w = ∑ i, ∑ w, F (Fin.cons i w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp F,Fintype.sum_prod_type]
  rfl

theorem skip_le {F : Links (n+1) k → ℝ} (h : ∀ w, 0 ≤ F w) :
    ∑ w : Links n k, F (skip w) ≤ ∑ y, F y := by
  have hi : Function.Injective (skip (n := n) (k := k)) :=
    fun _ _ he => funext fun j => Fin.succ_injective _ (congrFun he j)
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => h w

def baseline (F : Links (n+1) k → ℝ) := ∑ w : Links n k, F (skip w)
def singleSum (F : Links (n+1) k → ℝ) := ∑ j : Fin k, ∑ w : Links n k, F (star j w)

theorem star_total (F : Links (n+1) (k+1) → ℝ) :
    (n:ℝ) * baseline F + singleSum F =
    n * baseline (fun w => F (Fin.cons 0 w)) +
      ∑ i : Fin n, ((n:ℝ) * baseline (fun w => F (Fin.cons i.succ w)) +
        singleSum (fun w => F (Fin.cons i.succ w))) := by
  unfold baseline singleSum
  rw [Fin.sum_univ_succ (n := k)]
  simp only [sum_links (k := k) (n := n),skip_cons,star_zero,star_succ,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_add_distrib,← mul_sum, sum_comm (γ := Fin k)]
  ring

theorem split_le {F : Links (n+1) k → ℝ} (h : ∀ w, 0 ≤ F w) :
    (n:ℝ) * baseline F + singleSum F ≤ n * ∑ y, F y := by
  induction k with
  | zero =>
    simp [baseline,singleSum]
    exact le_of_eq (by congr 2; exact Subsingleton.elim _ _)
  | succ k ih =>
    rw [star_total,sum_links F,Fin.sum_univ_succ,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (skip_le (F := fun w => F (Fin.cons 0 w))
      fun _ => h _) (Nat.cast_nonneg _)) ?_
    rw [mul_sum]
    exact (sum_le_sum fun (i : Fin n) _ =>
        ih (F := fun w => F (Fin.cons i.succ w)) (fun _ => h _))

end
end Selection

