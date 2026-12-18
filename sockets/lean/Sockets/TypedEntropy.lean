module
public import Sockets.Charge

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

namespace Profile

def priorEntropy (P : Profile Q Y d m k) := (∑ i, entropy (P.prior i)) / d

def offset (P : Profile Q Y d m k) (t : ℝ) :=
  P.priorEntropy - ((∑ i, known (P.prior i) (P.obs i)) +
    t * ∑ r, known (joint P.priorAt) (P.fac r)) / d

/-- All factors use the same coefficient, regardless of their arities. -/
def uncertainty (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :=
  ((∑ i, remaining (P.prior i) (P.root t μ i)) - t * ∑ r, penalty (P.fac r) μ) / d

theorem prior_average (P : Profile Q Y d m k) (j : Fin k) (f : Q → ℝ) :
    (P.priorAt j).E f = (routes P.tag j).E (fun i => (P.prior (P.home i)).E f) := by
  change (∑ x, ((routes P.tag j).E fun i => P.prior (P.home i) x) * f x) = _
  simp only [← Dist.right]
  rw [← Dist.sum _ univ (fun i x => P.prior (P.home i) x * f x)]
  rfl

theorem received_cost (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :
    (∑ j, known (P.prior (P.home j)) (P.received t μ j)) =
      t * ∑ j, known (P.priorAt j) (message (P.fac (P.check j)) μ j) := by
  let f := fun j i => known (P.prior (P.home j)) (P.factors t μ i)
  have he (j) : known (P.prior (P.home j)) (P.received t μ j) =
      (routes P.tag j).E (f j) :=
    Dist.swap _ _ (fun x i => P.factors t μ i (fun v => phi (v x)))
  simp only [he]
  rw [route_sum (routes_sym P.tag) f,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change (routes P.tag j).E (fun i => (P.prior (P.home i)).E fun x =>
    P.factors t μ j (fun v => phi (v x))) = _
  rw [← prior_average]
  exact known_mix _ _ _

theorem Good.root_cost (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    (∑ i, known (P.prior i) (P.root t μ i)) =
      (∑ i, known (P.prior i) (P.obs i)) +
      t * ∑ j, known (P.priorAt j) (message (P.fac (P.check j)) μ j) := by
  rw [← P.received_cost t μ]
  exact consumed P.home P.prior (fun i => (l.obs i).toChan) l.ge (l.feeds ht μ)

theorem Good.root_entropy (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    (∑ i, remaining (P.prior i) (P.root t μ i)) = (∑ i, entropy (P.prior i)) -
      ((∑ i, known (P.prior i) (P.obs i)) +
       t * ∑ j, known (P.priorAt j) (message (P.fac (P.check j)) μ j)) +
      ∑ i, gain (P.root t μ i) (P.prior i) := by
  have hc (i) : Chan (P.root t μ i) (b*b^k) :=
    site_chan _ (fun i => (l.obs i).toChan) l.ge (l.feeds ht μ) i
  simp only [fun i => (hc i).site_entropy,sum_add_distrib,sum_sub_distrib,l.root_cost ht]

theorem Good.entropy_value (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : P.step t μ = μ) :
    P.uncertainty t μ = P.offset t + P.value t μ := by
  rw [uncertainty,l.root_entropy ht,l.loc.charge l.fac (l.bary ht hm),offset,
    priorEntropy,value,worth]
  ring

theorem Good.offset_one (l : P.Good b) : P.offset 1 = P.priorEntropy - P.conditional := by
  have hk {X : Type} [Fintype X] {D : Rate X} (h : Block D b) (p : Dist X) :
      p.E (trueCost D) = known p D := by simp only [known_atoms,funext (trueCost_atom h.toChan)]
  simp only [offset,one_mul,conditional,fun i => hk (l.obs i) (P.prior i),
    fun i => hk (l.fac i) (joint P.priorAt)]

end Profile

end
end Sockets

