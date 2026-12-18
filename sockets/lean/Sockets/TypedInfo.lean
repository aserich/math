module
public import Sockets.Truth

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

namespace Profile

def priorAt (P : Profile Q Y d m k) (i : Fin k) : Dist Q :=
  ⟨fun x => (routes P.tag i).E fun j => P.prior (P.home j) x,
   fun x => (routes P.tag i).nonneg fun _ => Dist.nn _ x,by
     rw [← Dist.sum _ univ (fun j x => P.prior (P.home j) x)]
     simp [Dist.const]⟩

theorem prior_eq (P : Profile Q Y d m k) :
    slotPrior P.model = P.priorAt := by
  classical
  funext i
  apply Selection.Dist.ext
  intro x
  change ((routes P.tag i).prod (joint P.prior)).E
    (fun z => if z.2 (P.home z.1) = x then 1 else 0) = _
  rw [Dist.prod_E]
  refine (routes P.tag i).eq fun j => ?_
  refine (joint_one P.prior (P.home j) (fun u => if u = x then 1 else 0)).trans ?_
  simp [Dist.E,mul_ite]

theorem Good.bary (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : P.step t μ = μ)
    (i : Fin k) : Bary (P.priorAt i) (μ i) := by
  have hh := l.ready.sound.B_bary (stage_allowed Q k l.ready.ge ht) μ i
  rwa [P.prior_eq,l.recursion ht,hm] at hh

def conditional (P : Profile Q Y d m k) :=
  ((∑ i, (P.prior i).E (trueCost (P.obs i))) +
   ∑ r, (joint P.priorAt).E (trueCost (P.fac r))) / d

def information (P : Profile Q Y d m k) (n : ℕ) := mutualInfo P.model P.tag n / d

theorem Good.mean (l : P.Good b) :
    meanCost P.model / d = P.conditional := by
  have hx (x : Config Q d) :
      trueCost P.model.localObs x = ∑ i, trueCost (P.obs i) (x i) :=
    trueCost_stack l.ge (fun i => (l.obs i).map (fun z : Config Q d => z i)) x
  have hy (x) : trueCost P.model.factor x = ∑ r, trueCost (P.fac r) x :=
    trueCost_stack l.ge l.fac x
  have hz (i) : P.model.prior.E (fun z => trueCost (P.obs i) (z i)) =
      (P.prior i).E (trueCost (P.obs i)) := joint_one _ i _
  simp only [meanCost,P.prior_eq,funext hx,funext hy,Dist.sum,hz,conditional]

/-- Mutual information given the observed matching, averaged over that
    matching. Each trueCost is a one-use conditional output divergence. -/
theorem Good.information_limit [NeZero d] [Nonempty Q] (l : P.Good b) :
    ∃ c, P.Optimizes 1 c ∧ Tendsto P.perVariable atTop (𝓝 c) ∧
      Tendsto P.information atTop (𝓝 (P.conditional - c)) := by
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨c,hc⟩ := l.ready.sound.maximum (stage_allowed Q k l.ready.ge ht)
  refine ⟨c/d,l.optimal ht hc,(l.ready.limit hc).div_const _,?_⟩
  rw [← l.mean,← sub_div]
  exact (l.ready.mutualInfo_limit hc).div_const _

end Profile


namespace Profile
theorem Good.information_bound [NeZero d] [Nonempty Q] (l : P.Good b) :
    ∃ c, (∃ μ, P.identityLaw 1 μ ∧ P.stated 1 μ = c ∧
        ∀ ν, P.identityLaw 1 ν → P.stated 1 ν ≤ c) ∧
      Tendsto P.perVariable atTop (𝓝 c) ∧ Tendsto P.information atTop (𝓝 (P.conditional - c)) := by
  obtain ⟨c,hc,hl,hi⟩ := l.information_limit
  refine ⟨c,?_,hl,hi⟩
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  simp only [l.identity_iff ht,stated,← expansion]
  exact hc

end Profile

end
end Sockets

