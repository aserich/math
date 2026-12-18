module
public import Bethe.EdgeLabels
public import Bethe.ExtendedVariational

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T : Tree} {c W : ℝ} {l : List ℕ} {i : ℕ}

theorem percolation_edge (hc : 0 < c) (x : T.V × Ω) (h : T.visits x.1 (l ++ [i])) :
    (T.bonds hc).visits x (l ++ [i]) ↔ (T.bonds hc).visits x l ∧
      (x.2 (T.edgeWord x.1 (l ++ [i]))).2 ≤
        T.w (T.arrival x.1 l) i / (1+c + T.w (T.arrival x.1 l) i) := by
  refine ((T.percolate hc).edge_condition x h).trans ?_
  change _ ∧ _ ≤ theta c (T.w (T.seeds.arrival x l).1 i) ↔ _
  rw [T.seeds_fst,theta]

theorem percolation_event (T : Tree) (hc : 0 < c) :
    T.percolation hc = (T.μ.prod law).real
      {x : T.V × Ω | Infinite ((T.bonds hc).Vertex x)} := by
  have he : {x | (T.bonds hc).size x = ∞} =
      {x : (T.bonds hc).V | Infinite ((T.bonds hc).Vertex x)} := by
    ext x; exact (T.bonds hc).infinite_vertices_iff x
  exact congrArg (Measure.real (T.bonds hc).μ) he

theorem finite_cluster_iff (hc : 0 < c) (h1 : c < 1) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hb : ∀ v, T.b v = 0) :
    T.bethe c = T.B₀ c ↔ ∀ᵐ x ∂T.μ.prod law, Finite ((T.bonds hc).Vertex x) := by
  rw [percolation_test hc h1 hW hf hb,T.percolation_event,measureReal_eq_zero_iff]
  erw [ae_iff]
  simp only [not_finite_iff_infinite]
  rfl

end
end Bethe.Tree
