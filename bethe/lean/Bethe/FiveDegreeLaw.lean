module
public import Bethe.FiveGraphs

@[expose] public section
namespace Bethe.Five
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Labels
variable {T : Tree} {v : T.V} {i j n : ℕ}


theorem average_degree_function (b : Bool) (f : ℕ → ℝ) :
    (∫ x, f ((world b).degree x) ∂(world b).μ) = (f 8 + 4*f 2)/5 := by
  erw [(model b).unroll_integral]
  have he (v : Fin 5) : f ((world b).degree v) =
      (if v = 0 then f 8 - f 2 else 0) + f 2 := by
    rw [degree,degrees];split <;> ring
  change (∑ v : Fin 5, f ((world b).degree v)) / (Fintype.card (Fin 5) : ℝ) = _
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  norm_num
  ring

theorem same_degree :
    (world false).μ.map (world false).degree = (world true).μ.map (world true).degree := by
  have he (b : Bool) : (world b).μ.map (world b).degree =
      (equiprobable (Fin 5)).map degrees := by
    have hh : (world b).degree = degrees := funext (degree b)
    rw [hh];rfl
  rw [he false,he true]

theorem same_floor (b : Bool) :
    (world b).B₀ (1/2) = log (3/2) + (8/5)*baseBond (1/2) (3/4) := by
  let f (n : ℕ) := (n:ℝ)*baseBond (1/2) (3/4)
  have he : (world b).star (fun v i => baseBond (1/2) ((world b).w v i)) =
      fun v => f ((world b).degree v) := by
    funext v
    unfold Tree.star f Tree.degree
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi; exact congrArg (baseBond (1/2)) (weight b v i hi)
  rw [B₀,he,average_degree_function]
  unfold f
  norm_num
  ring

theorem first :
    (world false).bethe (1/2) = (world false).B₀ (1/2) :=
  (percolation_test hc (by norm_num) (marks false)
    (model false).unroll_finite (fun _ => rfl)).mpr (extinct (weight false) alternation)

theorem second_bonus :
    1/(5*6^3) ≤ ∫ x, ((world true).bonds hc).surplus x ∂((world true).bonds hc).μ := by
  erw [total_bonus (model true).unroll_finite,(model true).unroll_integral (bonus (world true))]
  have he := (bonus_bound (weight true) short_edges).trans
    (Finset.single_le_sum (s:=(univ : Finset (Fin 5))) (f:=fun v : Fin 5 => bonus (world true) v)
      (fun v _ => bonus_nn (world true) v) (mem_univ (0 : Fin 5)))
  have hn : (base true).n = 5 := by simp [Graph.n,base]
  rw [hn]
  exact (by norm_num : (1:ℝ)/(5*6^3) ≤ (1/6)^3/5).trans
    (div_le_div_of_nonneg_right he (by norm_num))

theorem second :
    (world true).B₀ (1/2) + log (3/2)/(10*6^3) ≤ (world true).bethe (1/2) := by
  have h := (order_lub hc (marks true)).1
    ⟨_,(world true).percolate_local hc,(world true).theta_finite hc (marks true)
      (model true).unroll_finite,rfl⟩
  rw [percolation_value _ hc (marks true) (model true).unroll_finite (fun _ => rfl),
    show (1:ℝ)+1/2=3/2 by norm_num] at h
  refine le_trans (add_le_add le_rfl ?_) h
  linarith only [mul_le_mul_of_nonneg_left second_bonus (log_nonneg (by norm_num : (1:ℝ) ≤ 3/2))]

/-- Same full root degree distribution, quantitatively different pressures. -/
theorem degree_law_example :
    (world false).μ.map (world false).degree = (world true).μ.map (world true).degree ∧
    (world false).bethe (1/2) + log (3/2)/(10*6^3) ≤ (world true).bethe (1/2) ∧
    (world false).bethe (1/2) < (world true).bethe (1/2) := by
  refine ⟨same_degree,?_⟩
  have h := second
  rw [first,same_floor false]
  rw [same_floor true] at h
  exact ⟨h,lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos
    (log_pos (by norm_num : (1:ℝ) < 3/2)) (by norm_num))) h⟩

end
end Bethe.Five
