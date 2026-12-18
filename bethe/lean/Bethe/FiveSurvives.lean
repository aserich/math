module
public import Bethe.FiveProbability

@[expose] public section
namespace Bethe.Five
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Labels
variable {T : Tree} {v : T.V} {i j n : ℕ}


def loops (T : Tree) (v : T.V) := (T.ports v).filter (fun i => T.move v i = v)

variable (hw : uniform T) (hl : 6 ≤ (loops T v).card)
include hw hl

theorem lower_step (n : ℕ) (h : ∀ i, 1/2 ≤ T.probability hc n v i) (i : ℕ) :
    1-(5/6)^5 ≤ T.probability hc (n+1) v i := by
  have he : 5 ≤ ((loops T v).erase i).card := by
    by_cases hn : i ∈ loops T v
    · rw [card_erase_of_mem hn]; omega
    rw [erase_eq_of_notMem hn];omega
  obtain ⟨s,hs,hc'⟩ := exists_subset_card_eq he
  have hsub : s ⊆ (T.ports v).erase i := hs.trans (erase_subset_erase _ (filter_subset _ _))
  rw [prob_step,young]
  apply sub_le_sub_left
  refine (prod_le_prod_of_subset_of_le_one₀ hsub
    (fun j _ => sub_nonneg.mpr (loss_unit T n v j).2)
    (fun j _ _ => sub_le_self _ (loss_unit T n v j).1)).trans ?_
  have hle (j : ℕ) (hj : j ∈ s) :
      1 - theta (1/2) (T.w v j) * T.flip (T.probability hc n) v j ≤ 5/6 := by
    obtain ⟨hp,hq⟩ := mem_filter.mp (mem_erase.mp (hs hj)).2
    rw [hw _ _ hp,theta_eq,Tree.flip,hq]
    linarith only [h (T.back v j)]
  simpa only [prod_const,hc'] using prod_le_prod₀
    (fun j _ => sub_nonneg.mpr (loss_unit T n v j).2) hle

theorem forward (i : ℕ) : 1/2 < T.survives hc v i := by
  have hh (n : ℕ) : ∀ i, 1-(5/6)^5 ≤ T.probability hc n v i := by
    induction n with
    | zero => intro j; rw [prob_zero];norm_num
    | succ n ih => exact lower_step hw hl _ (fun j => (by norm_num : (1:ℝ)/2 ≤ 1-(5/6)^5).trans (ih j))
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1-(5/6)^5)
    (ge_of_tendsto' (T.prob_limit hc v i) (fun n => hh n i))

theorem through (hj : j ∈ loops T v) : 1/6 < T.through hc v j := by
  obtain ⟨hp,hq⟩ := mem_filter.mp hj
  rw [Tree.through, hw _ _ hp, theta_eq,Tree.flip,hq]
  linarith only [forward hw hl (T.back v j)]

end
end Bethe.Five
