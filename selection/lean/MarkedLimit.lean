import Selection.MarkGraph
import SideLimit

open Selection MeasureTheory InformationTheory Filter Topology
open Sparse.Process
noncomputable section
namespace Sparse.Side

/-- Borel exposure on the entire likelihood box. The two limits use actual
laws on lists of ordered graph tuples and tagged side observations. -/
theorem marked_limit {Q : Type} [Fintype Q] {b t : ℝ} {k : ℕ} {W : (Fin k → Q) → ℝ}
    (hb : 1 < b) (ξ : Measure (box Q 0 b)) [IsFiniteMeasure ξ]
    (hw : ∀ i, W i ∈ Set.Icc 0 b) (hk : 1 ≤ k) (p : Selection.Dist Q) (ht : 0 ≤ t) :
    ∃ (L : Rate Q) (c : ℝ), Valid L b ∧
        Realizes ξ Subtype.val L ∧ Optimum p W t L c ∧
        Tendsto (fun n => (klDiv (data p W t ξ Subtype.val n)
          (poisson (intensity ξ n k t))).toReal / n) atTop (𝓝 c) ∧
        Tendsto (fun n => (entropy (iid p n) - residual p W t ξ Subtype.val L n) / n)
          atTop (𝓝 (t * truth p W + known p L - c)) := by
  obtain ⟨L,c,hl,hx,ho,he⟩ := borel hb ξ hw hk p ht
  have r : Realizes ξ Subtype.val L :=
    ⟨continuous_subtype_val,fun x i => (x.property i).1,hx⟩
  have : CompactSpace (box Q 0 b) := isCompact_iff_compactSpace.mp (compact_box Q 0 b)
  exact ⟨L,c,hl,r,ho,r.limits hl hw p ht he⟩
end Sparse.Side
