module
public import Bethe.Shares

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable (T : Tree)

/-- There is a non-backtracking open path of length n avoiding
the named port at the starting vertex. -/
def reach : ℕ → T.V → ℕ → Prop
  | 0 => fun _ _ => True
  | n+1 => fun v i => ∃ j ∈ (T.ports v).erase i, T.flip (reach n) v j

theorem reach_meas (n i : ℕ) : Measurable fun v => T.reach n v i := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    rw [← measurableSet_setOfPred]
    have he : {v | T.reach (n+1) v i} = ⋃ j, {v | j ∈ (T.ports v).erase i} ∩
        {v | T.flip (T.reach n) v j} := by ext; simp only [reach,Set.mem_ofPred,Set.mem_iUnion,Set.mem_inter_iff]
    rw [he]
    exact MeasurableSet.iUnion fun j => ((measurableSet_mem_finset j).preimage (T.merase i)).inter
      (measurableSet_setOfPred.mpr (T.mflip (f:=T.reach n) ih j))

theorem reach_le {v : T.V} {i n : ℕ} (h : T.reach (n+1) v i) : T.reach n v i := by
  induction n generalizing v i with
  | zero => trivial
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := h
    exact ⟨_,hj,ih h⟩

theorem side_reach {v : T.V} {i : ℕ} (h : T.side v i = ∞) (n : ℕ) : T.reach n v i := by
  induction n generalizing v i with
  | zero => trivial
  | succ n ih =>
    obtain ⟨j,hj,he⟩ := T.other_ray.mp h
    exact ⟨j,mem_erase.mpr ⟨he,(mem_filter.mp hj).1⟩,ih (mem_filter.mp hj).2⟩

theorem reach_lower {v : T.V} {i n : ℕ} (h : T.reach n v i) :
    (n:ℝ≥0∞) ≤ T.side v i := by
  induction n generalizing v i with
  | zero => simp
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := h
    rw [Nat.cast_succ,add_comm]
    unfold side
    rw [T.branch_eq]
    exact add_le_add le_rfl ((ih h).trans (single_le_sum (f:=T.flip T.side v) (fun _ _ => bot_le) hj))

theorem all_reach (v : T.V) (i : ℕ) : (∀ n, T.reach n v i) ↔ T.side v i = ∞ := by
  refine ⟨fun h => ?_,fun h => T.side_reach h⟩
  by_contra ht
  obtain ⟨n,hn⟩ := exists_nat_gt (T.side v i).toReal
  exact hn.not_ge (by simpa only [ENNReal.toReal_natCast] using
    ENNReal.toReal_mono ht (T.reach_lower (h n)))

def spare (v : T.V) := (T.ports v).sup id + 1
theorem spare_out (v : T.V) : T.spare v ∉ T.ports v := by
  intro hi
  exact (Nat.not_succ_le_self _) (le_sup (f:=id) hi)

theorem no_port {v : T.V} {i : ℕ} (hi : i ∉ T.ports v) : T.side v i = T.size v := by
  rw [side,T.branch_eq,erase_eq_of_notMem hi];rfl

end
end Bethe.Tree
