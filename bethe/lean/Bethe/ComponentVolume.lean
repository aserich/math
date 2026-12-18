module
public import Bethe.MassTransport

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Tree) {v u : T.V} {l q : List ℕ} {i j : ℕ}

theorem branch_words (f : T.V → ℝ≥0∞) (r : ℕ) (v : T.V) (a : ℕ) :
    (∑ l ∈ T.layers r v ((T.ports v).erase a), f (T.arrival v l)) = T.branch f r v a := by
  induction r generalizing v a with
  | zero => simp [layers,branch]
  | succ r ih =>
    rw [T.sum_layers,branch]
    exact congrArg (f v + ·) (sum_congr rfl fun i _ => ih _ _)

theorem ball_words (f : T.V → ℝ≥0∞) (r : ℕ) (v : T.V) :
    (∑ l ∈ T.layers (r+1) v (T.ports v), f (T.arrival v l)) = T.ballMass f r v := by
  rw [T.sum_layers,ballMass]
  exact congrArg (f v + ·) (sum_congr rfl fun i _ => T.branch_words f _ _ _)

/-- The recursive total is the sum over actual vertices, with no
integrability assumption. This applies also to the open component. -/
theorem sum_vertices (f : T.V → ℝ≥0∞) (v : T.V) :
    (∑' u : T.Vertex v, f (T.arrival v u.val)) = T.mass f v := by
  rw [T.over_tree v (fun l => f (T.arrival v l))]
  simp_rw [T.ball_words]
  apply tendsto_nhds_unique _ (T.ballMass_lim f v)
  apply tendsto_atTop_iSup
  exact fun _ _ h => add_le_add le_rfl (sum_le_sum fun i _ => T.branch_mono _ _ _ h)

theorem vertex_count (v : T.V) : T.size v = (ENat.card (T.Vertex v) : ℝ≥0∞) := by
  rw [size,← T.sum_vertices]
  exact ENNReal.tsum_one

theorem infinite_vertices_iff (v : T.V) : T.size v = ∞ ↔ Infinite (T.Vertex v) := by
  rw [T.vertex_count,ENat.toENNReal_eq_top,ENat.card_eq_top]

theorem infinite_correction (c : ℝ) (v : T.V) [Infinite (T.Vertex v)] :
    T.correction c v = 0 := by
  simp [correction,reciprocal,(T.infinite_vertices_iff v).mpr inferInstance]

theorem finite_correction (c : ℝ) (v : T.V) [Fintype (T.Vertex v)] :
    T.correction c v = (Fintype.card (T.Vertex v) : ℝ)⁻¹ *
      log (1+c*exp (-(∑ u : T.Vertex v, T.b (T.arrival v u.val)))) := by
  have he : T.fieldSum v = ENNReal.ofReal (∑ u : T.Vertex v, T.b (T.arrival v u.val)) := by
    rw [fieldSum,← T.sum_vertices,tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => T.hb _)]
  have hs : T.size v = (Fintype.card (T.Vertex v) : ℝ≥0∞) := by
    rw [size,← T.sum_vertices,tsum_fintype]
    simp
  rw [correction,reciprocal,he,hs,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sum_nonneg fun _ _ => T.hb _)]

end
end Bethe.Tree
