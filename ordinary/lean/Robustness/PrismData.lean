module

public import Robustness.Prism
public import RowLP.Mixing

@[expose] public section

/-! Both bounds in the separation are sharp. The pair table is a raw
bilinear score table with common correlation one quarter. -/

namespace RowLP.Prism
open MultiView.Many Finset Matrix
noncomputable section

def data (t : Coord V I (Fin 6)) : ℝ := if star t.2 t.1.1 = t.1.2 then 2 else 0

theorem pair_count : ∀ p : Edge V, ∀ i j : I,
    (∑ k : Fin 6, if star k p.val.1 = i ∧ star k p.val.2 = j then 1 else 0) =
    point (p,i,j) := by decide

theorem realization :
    linear (RowLP.Common.blocks (Fin 6) (1/4)) data = weight W := by
  have ht : pairValue (RowLP.Common.blocks (Fin 6) (1/4)) data = W := by
    funext p
    rcases p with ⟨p,i,j⟩
    have h : (∑ k : Fin 6, if star k p.val.1 = i ∧ star k p.val.2 = j then (1:ℝ) else 0) =
        W (p,i,j) := by unfold W; exact_mod_cast pair_count p i j
    rw [← h]
    simp only [pairValue,RowLP.Common.blocks,mulVec_diagonal,dotProduct]
    apply sum_congr rfl
    intro k _
    by_cases hi : star k p.val.1 = i <;> by_cases hj : star k p.val.2 = j <;>
      norm_num [MultiView.Many.row,data,left,right,hi,hj]
  rw [linear,ht]

def order : Orders V I := fun v =>
  if v = 0 then Equiv.refl _
  else if v = 1 then (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  else Equiv.swap 0 2

theorem partition_attains :
    ∃ z, Feasible z ∧ value (weight W) z = 8 := by
  refine ⟨plan (inverse order) (truth 0),feasible _ (truth_feasible 0),?_⟩
  rw [← value_inv order,plan_inverse,value,eval_truth]
  have hv : (∑ i : I, tally (reindex order (MultiView.Many.diag i))) = 8 := by decide
  unfold plan
  simp_rw [pair_sum]
  exact_mod_cast hv

theorem distinct_optima :
    let w := linear (RowLP.Common.blocks (Fin 6) (1/4)) data
    ((∃ z, Rows z ∧ value w z = 9) ∧ (∀ z, Rows z → value w z ≤ 9)) ∧
    ((∃ z, Feasible z ∧ value w z = 8) ∧ (∀ z, Feasible z → value w z ≤ 8)) := by
  rw [realization]
  exact ⟨⟨⟨_,rows,attains⟩,fun _ h => row_upper h⟩, partition_attains,fun _ h => partition_upper h⟩

end
end RowLP.Prism
