module
public import Bethe.DegreeMeans

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

def logWeight (x : ℝ) := log (1+x)

theorem logWeight_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logWeight x-logWeight y ≤ |x-y| := by
  have hp := add_pos_of_pos_of_nonneg one_pos hy
  rw [logWeight,logWeight,← Real.log_div (by positivity) hp.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith [le_abs_self (x-y),mul_nonneg (abs_nonneg (x-y)) hy]

theorem logWeight_tariff (W : ℝ) : Tree.Tariff W logWeight := by
  refine ⟨(measurable_const.add measurable_id).log,fun x hx =>
    ⟨log_nonneg (le_add_of_nonneg_right hx.1),
      (log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hx.1)).trans ?_⟩,?_⟩
  · linarith [hx.2]
  intro x hx y hy
  exact abs_sub_le_iff.mpr ⟨logWeight_bound hx.1 hy.1,
    (logWeight_bound hy.1 hx.1).trans_eq (abs_sub_comm ..)⟩

namespace Model
open Graph
variable {G : Graph} (M : Model G)

/-- Log partition function per vertex before division by the bond factors. -/
def original := log (G.Z M.c M.b M.w) / G.n

theorem bill_sum :
    ∑ v : G.V, M.unroll.bill logWeight v = (∑ e, log (1+M.w e)) * 2 := by
  change (∑ v, ∑ i ∈ G.portSet v, logWeight (M.portWeight i)) = _
  rw [G.vertex_sum (fun _ i => logWeight (M.portWeight i)),Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool,portWeight_num,logWeight]
  ring

theorem original_eq : M.original =
    M.pressure + (∫ v, M.unroll.bill logWeight v ∂M.unroll.μ) / 2 := by
  rw [original,pressure,P,M.unroll_integral (M.unroll.bill logWeight),M.bill_sum]
  ring

end Model

namespace TreeSequence
variable {G : ℕ → Graph} {M : ∀ n, Model (G n)} {T : Tree} {c W : ℝ}

theorem original_limit (h : TreeSequence M T c W) (hm : T.FiniteMean)
    (he : Tendsto (fun n => (M n).unroll.degreeMean) atTop (𝓝 T.degreeMean)) :
    Tendsto (fun n => (M n).original) atTop
      (𝓝 (T.bethe c + (∫ v, T.bill logWeight v ∂T.μ) / 2)) := by
  have hl := h.converges.bill_limit (logWeight_tariff W) h.target
    (fun n => (M n).unroll_bounded (h.bounded n)) hm (fun n => (M n).unroll_finite) he
  exact (h.limits.1.add (hl.div_const 2)).congr'
    (Eventually.of_forall fun n => (M n).original_eq.symm)

variable {D : GW.Data W} [D.Positive]

theorem gw (h : TreeSequence M D.limitTree c W)
    (he : Tendsto (fun n => (M n).unroll.degreeMean) atTop (𝓝 D.mean)) :
    Tendsto (fun n => (M n).original) atTop (𝓝 (D.limitTree.bethe c + D.correction)) := by
  have ht : D.limitTree.degreeMean = D.mean := D.mean_degree
  have hh : (∫ v, D.limitTree.bill logWeight v ∂D.limitTree.μ) / 2 = D.correction := by
    refine (congrArg (· / 2) D.branches.fee_mean).trans ?_
    rw [GW.Data.correction]
    ring
  rw [← hh]
  exact h.original_limit D.finite_mean (ht.symm ▸ he)

/-- The unnormalized RDE formula under uniform integrability of degrees. -/
theorem rde (h : TreeSequence M D.limitTree c W) (hi : Tree.UI (fun n => (M n).unroll)) :
    ∃ ξ : GW.Law, D.R c ξ = ξ.μ ∧
      (∀ η : GW.Law, D.R c η = η.μ → D.J c η ≤ D.J c ξ) ∧
      Tendsto (fun n => (M n).original) atTop (𝓝 (D.J c ξ)) := by
  obtain ⟨ξ,he,hj,hs⟩ := D.maximizing_law h.positive
  refine ⟨ξ,he,hs,?_⟩
  rw [hj]
  exact h.gw (D.mean_degree ▸ h.converges.mean_limit D.finite_mean
    (fun n => (M n).unroll_finite) hi)

end TreeSequence
end
end Bethe
