module

public import RowLP.Separation
public import RowLP.Mixing

@[expose] public section

/-! Both bounds in the separation are sharp. The pair table is a raw
bilinear score table with common correlation one quarter. -/

namespace RowLP.Separation
open MultiView.Many Finset Matrix
noncomputable section

def data (t : Coord V I (Fin 6)) : ℝ := if starAt t.2 t.1.1 = t.1.2 then 2 else 0

theorem pair_count : ∀ p : Edge V, ∀ i j : I,
    (∑ k : Fin 6, if starAt k p.val.1 = i ∧ starAt k p.val.2 = j then 1 else 0) =
    point (p,i,j) := by decide

theorem realization :
    linear (RowLP.Common.blocks (Fin 6) (1/4)) data = weight W := by
  have ht : pairValue (RowLP.Common.blocks (Fin 6) (1/4)) data = W := by
    funext p
    rcases p with ⟨p,i,j⟩
    have h : (∑ k : Fin 6, if starAt k p.val.1 = i ∧ starAt k p.val.2 = j then (1:ℝ) else 0) =
        W (p,i,j) := by unfold W; exact_mod_cast pair_count p i j
    rw [← h]
    simp only [pairValue,RowLP.Common.blocks,mulVec_diagonal,dotProduct]
    apply sum_congr rfl
    intro k _
    by_cases hi : starAt k p.val.1 = i <;> by_cases hj : starAt k p.val.2 = j <;>
      norm_num [MultiView.Many.row,data,left,right,hi,hj]
  rw [linear,ht]

def order : Orders V I := fun v =>
  if v = 0 then Equiv.refl _
  else if v = 1 then Equiv.swap 0 2 |>.trans (Equiv.swap 1 0)
  else if v = 2 then Equiv.refl _
  else Equiv.swap 0 1 |>.trans (Equiv.swap 2 0)

theorem partition_attains :
    ∃ z, Feasible z ∧ value (weight W) z = 16 := by
  refine ⟨plan (inverse order) (truth 0),feasible _ (truth_feasible 0),?_⟩
  rw [← value_inv order,plan_inverse,value,eval_truth]
  have hv : (∑ i : I, tally (reindex order (MultiView.Many.diag i))) = 16 := by decide
  unfold plan
  simp_rw [pair_sum]
  exact_mod_cast hv

theorem distinct_optima :
    let w := linear (RowLP.Common.blocks (Fin 6) (1/4)) data
    ((∃ z, Rows z ∧ value w z = 18) ∧ (∀ z, Rows z → value w z ≤ 18)) ∧
    ((∃ z, Feasible z ∧ value w z = 16) ∧ (∀ z, Feasible z → value w z ≤ 16)) := by
  rw [realization]
  exact ⟨⟨strict_separation.1,strict_separation.2.1⟩, partition_attains,strict_separation.2.2⟩

end
end RowLP.Separation
