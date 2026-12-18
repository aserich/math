module
public import Sockets.ConditionalEntropy

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

namespace Profile

def direct (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :=
  ((∑ i, P.root t μ i (fun v => weighted (P.prior i) entropy ((P.prior i : Q → ℝ)*v))) -
    t * ∑ r, P.fac r (fun w => inputs μ fun u =>
      weighted (joint u) totalCorrelation ((joint u : Config Q k → ℝ)*w))) / d

theorem Good.direct_eq (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    P.direct t μ = P.uncertainty t μ := by
  have he (r) : P.fac r (fun w => inputs μ fun u =>
      weighted (joint u) totalCorrelation ((joint u : Config Q k → ℝ)*w)) = penalty (P.fac r) μ := by
    refine (l.fac r).eq fun w hw => congrArg (inputs μ) (funext fun u => ?_)
    rw [weighted_eq _ _ (mul_nonneg (joint u).nn (box_nn hw))]
    rfl
  have hc (i) : Chan (P.root t μ i) (b*b^k) :=
    site_chan _ (fun i => (l.obs i).toChan) l.ge (l.feeds ht μ) i
  simp only [direct,uncertainty,remaining,he,fun i => (hc i).out_test _ entropy_ct]

theorem Good.direct_limit [NeZero d] [Nonempty Q] (l : P.Good b) :
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ μ, P.identityLaw t μ ∧ P.direct t μ = C t ∧
        ∀ ν, P.identityLaw t ν → P.direct t ν ≤ C t) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto P.posteriorEntropy atTop (𝓝 (C 1)) := by
  obtain ⟨C,hC,hs,hl⟩ := l.uncertainty_formula
  refine ⟨C,fun t ht => ?_,hs,hl⟩
  simp only [l.direct_eq ht]
  exact hC t ht

end Profile

end
end Sockets

