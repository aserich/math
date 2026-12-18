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


variable (hw : uniform T) (ha : alternate T)
include hw ha

theorem shrink (n : ℕ) :
    ∀ v, ∀ i ∈ T.ports v, T.probability hc (2*n) v i ≤ (7/9)^n := by
  induction n with
  | zero => intro v i _;rw [pow_zero];exact (prob_unit _ _ _ _).2
  | succ n ih =>
    intro v i hi
    rw [Nat.mul_succ,pow_succ']
    exact two_steps hw ha _ ih v i hi

theorem die (v : T.V) (hi : i ∈ T.ports v) : T.survives hc v i = 0 := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 2*n by omega) tendsto_id
  exact le_antisymm (le_of_tendsto_of_tendsto'
    ((T.prob_limit hc v i).comp ht)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 7/9) (by norm_num))
      (fun n => shrink hw ha n v i hi)) measureReal_nonneg

theorem extinct : T.percolation hc = 0 := by
  apply (T.no_survival_iff hc).mpr
  filter_upwards with v
  rw [T.escapes_eq hc v,T.survives_step hc,erase_eq_of_notMem (T.spare_out v)]
  have he : ∀ i ∈ T.ports v, 1-T.through hc v i = 1 := by
    intro i hi
    rw [Tree.through,Tree.flip,die hw ha _ (T.incidence _ _ hi)];ring
  rw [prod_eq_one he,sub_self]

end
end Bethe.Five
