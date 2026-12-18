module
public import Sockets.Profile

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

namespace Profile.Good

theorem cost (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) (i : Fin k) :
    Offset (receive P.model (stage Q k t) μ i) (liftTo P.home (P.received t μ) i)
      (P.shift t μ i) := by
  let v : Config Q d → Q := fun z => z (P.home i)
  let A (j : Fin k) := pull (message (stack P.fac) μ j) v
  let R (j : Fin k) := pull (message (P.fac (P.check j)) μ j) v
  have ha (j) : Chan (A j) (b^m) := (message_chan (stack_block l.ge l.fac).toChan μ j).lift_map v
  have hr (j) : Chan (R j) b := (message_chan (l.fac (P.check j)).toChan μ j).lift_map v
  have he (j) := (l.loc.shift l.ge l.fac μ j v).dilute (ha j) (hr j) ht
  exact Offset.mixture he (one_le_pow₀ l.ge) l.ge (fun j => convex_chan (ha j) ht)
    (fun j => convex_chan (hr j) ht) (routes P.tag) i

theorem pricing (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    F P.model (sent P.model (stage Q k t) μ) =
    (∑ i, gain (P.root t μ i) (P.prior i)) + ∑ j, P.shift t μ j := by
  have he := (Offset.series (l.cost ht μ) (one_le_pow₀ l.ge) l.ge (l.whole ht μ)
    (l.raw ht μ)).adjoin (testRow_chan l.ge (fun i => (l.obs i).toChan))
      (stack_chan (one_le_pow₀ l.ge) (l.whole ht μ)) (stack_chan l.ge (l.raw ht μ))
  refine Eq.trans (he.pay (joint P.prior)) ?_
  exact congrArg (· + _) (sites_pay P.home l.ge (fun i => (l.obs i).toChan)
    l.ge (l.feeds ht μ) P.prior)

theorem hole_law (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) (j : Fin k) :
    report P.model.prior P.model.port
      (hole P.model.prior P.model.localObs (receive P.model (stage Q k t) μ)) j =
    P.without t μ j := by
  have he := (Offset.skip (l.cost ht μ) (one_le_pow₀ l.ge) l.ge (l.whole ht μ)
    (l.raw ht μ) j).adjoin (testRow_chan l.ge (fun i => (l.obs i).toChan))
      (stack_chan (one_le_pow₀ l.ge) (omit_chan (one_le_pow₀ l.ge) (l.whole ht μ) j))
      (stack_chan l.ge (omit_chan l.ge (l.raw ht μ) j))
  refine Eq.trans ?_ (sites_hole P.home l.ge (fun i => (l.obs i).toChan)
    l.ge (l.feeds ht μ) P.prior j)
  exact congrArg (project (joint P.prior) (P.model.port j)) (he.law (joint P.prior))

theorem recursion (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    B P.model (stage Q k t) μ = P.step t μ := by
  funext i
  apply av_ext
  intro f hf
  rw [B,cavity,transposeLaws,step,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf]
  exact (routes P.tag i).eq fun j => congrArg (fun z => av z f) (l.hole_law ht μ j)

omit [DecidableEq Y] in
theorem split (l : P.Good b) (μ : Fin k → Trial Q) :
    H (stack P.fac) μ = ∑ r, H (P.fac r) μ :=
  l.loc.split_H l.ge (fun i => (l.fac i).toChan) μ

theorem total (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :
    ∑ i, P.shift t μ i = t * (k * H (stack P.fac) μ - ∑ j, H (P.fac (P.check j)) μ) := by
  let f (j : Fin k) := t * (H (stack P.fac) μ - H (P.fac (P.check j)) μ)
  refine (route_sum (routes_sym P.tag) (fun _ => f)).trans ?_
  simp only [f,Dist.const,← mul_sum,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem objective (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    J P.model (stage Q k t) μ = P.worth t μ := by
  rw [J,l.pricing ht,total,worth]
  change _ - ((k:ℝ)-1)*t*H (stack P.fac) μ = _
  rw [l.split]
  ring

end Profile.Good

end
end Sockets

