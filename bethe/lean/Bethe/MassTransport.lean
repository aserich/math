module
public import Bethe.PointTransport

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Tree) {v u : T.V} {l q : List ℕ} {i j : ℕ}

theorem sum_pairs (v : T.V) (a : List ℕ → List ℕ → ℝ≥0∞) :
    (∑' u : T.Vertex v, a u.val (T.itinerary v u.val)) =
    ∑' (l : List ℕ) (q : List ℕ), if T.pairVisit v l q then a l q else 0 := by
  refine (_root_.tsum_subtype {l | T.visits v l} (fun l => a l (T.itinerary v l))).trans ?_
  refine tsum_congr fun l => ?_
  rw [tsum_eq_single (T.itinerary v l)]
  · by_cases h : T.visits v l <;> simp [h,pairVisit,Set.indicator]
  exact fun q h => by simp [pairVisit,Ne.symm h]

theorem integral_pairs {a : List ℕ → List ℕ → T.V → ℝ≥0∞}
    (hm : ∀ l q, Measurable (a l q)) :
    (∫⁻ v, ∑' u : T.Vertex v, a u.val (T.itinerary v u.val) v ∂T.μ) =
      ∑' (l : List ℕ) (q : List ℕ), ∫⁻ v, if T.pairVisit v l q then a l q v else 0 ∂T.μ := by
  have he (v : T.V) := T.sum_pairs v (fun l q => a l q v)
  have hg (l q : List ℕ) :
      Measurable (fun v => if T.pairVisit v l q then a l q v else 0) :=
    Measurable.ite (T.pairVisit_meas l q) (hm l q) measurable_const
  simp_rw [he]
  rw [lintegral_tsum (fun l => (Measurable.tsum (hg l)).aemeasurable)]
  exact tsum_congr fun l => lintegral_tsum fun q => (hg l q).aemeasurable

/-- Full mass transport on all vertices of the unfolded tree. A transport
may distinguish its two roots and can use the entire marked state. There
is no moment or integrability hypothesis. -/
theorem mass_transport (f : T.V → List ℕ → ℝ≥0∞) (hf : ∀ l, Measurable (fun v => f v l)) :
    (∫⁻ v, ∑' u : T.Vertex v, f v u.val ∂T.μ) =
      ∫⁻ v, ∑' u : T.Vertex v, f (T.arrival v u.val) (T.itinerary v u.val) ∂T.μ := by
  refine (T.integral_pairs (a:=fun l _ v => f v l) (fun l _ => hf l)).trans ?_
  refine Eq.trans ?_ (T.integral_pairs (a:=fun q l v => f (T.arrival v q) l)
    (fun q l => (hf l).comp (T.marrival q))).symm
  rw [tsum_comm]
  exact tsum_congr fun q => tsum_congr fun l => T.word_balance l q (hf l)

end
end Bethe.Tree
