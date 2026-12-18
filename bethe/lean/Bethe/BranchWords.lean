module
public import Bethe.PercolationEvent
public import Bethe.WordPresentation

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


variable (T) (v : T.V) (i : ℕ)

/-- Descendants of the root through port i, enumerated by the
remaining nonbacktracking port word. -/
abbrev Beyond := {l : List ℕ // T.visits v (i::l)}

theorem through_iff (hi : i ∈ T.ports v) (l : List ℕ) :
    T.visits v (i::l) ↔ T.walks (T.move v i) (T.onward v i) l :=
  and_iff_right hi

theorem beyond_card (hi : i ∈ T.ports v) :
    T.flip T.side v i = (ENat.card (T.Beyond v i) : ℝ≥0∞) := by
  let s (n : ℕ) := (T.layers n (T.move v i) (T.onward v i)).subtype
    (fun l => T.visits v (i::l))
  have hs (t : Finset (T.Beyond v i)) : ∃ n, t ⊆ s n := by
    refine ⟨(t.sup fun l => l.val.length)+1,?_⟩
    intro l hl
    unfold s
    rw [mem_subtype,mem_layers]
    exact ⟨(T.through_iff v i hi _).mp l.property,
      Nat.lt_succ_of_le (le_sup (f:=fun a : T.Beyond v i => a.val.length) hl)⟩
  rw [← ENNReal.tsum_one,tsum_eq_iSup_sum' s hs,flip,side,half]
  refine iSup_congr fun n => ?_
  rw [← T.branch_words]
  exact (sum_subtype_of_mem (fun _ => (1:ℝ≥0∞)) (fun l h =>
    (T.through_iff v i hi _).mpr ((T.mem_layers _ _ _ l).mp h).1)).symm

theorem through_infinite :
    i ∈ T.rays v ↔ i ∈ T.ports v ∧ Infinite (T.Beyond v i) := by
  rw [rays,mem_filter]
  exact and_congr_right (fun hi => by rw [T.beyond_card v i hi,ENat.toENNReal_eq_top,ENat.card_eq_top])

/-- Number of incident branches containing infinitely many vertices. -/
theorem ray_count : T.N v =
    ((T.ports v).filter (fun j => Infinite (T.Beyond v j))).card := by
  unfold N
  congr 1
  ext j
  rw [mem_filter,T.through_infinite]

end
end Bethe.Tree
