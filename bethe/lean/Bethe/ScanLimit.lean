module
public import Bethe.BinTransport

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

theorem Policy.converge {I : Type} [Fintype I] (H : (I → Bool) → ℝ)
    (U : Policy I Bool) (V : ℕ → Policy I Bool)
    (he : ∀ᵐ w ∂labels I, ∀ᶠ n in atTop, ∀ e, (V n).p w e = U.p w e) :
    Tendsto (fun n => (V n).value H) atTop (𝓝 (U.value H)) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun y => |H y|)).bddAbove
  refine tendsto_integral_of_dominated_convergence (μ:=labels I) (F:=fun n => (V n).payoff H)
    (fun _ => (Fintype.card I:ℝ)*2 + C)
    (fun n => ((V n).payoff_int _).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs,Policy.payoff]
    refine (abs_add_le ..).trans (add_le_add ?_ (hC (Set.mem_range_self _)))
    rw [abs_of_nonneg (sum_nonneg fun _ _ => Dist.H_nonneg _)]
    simpa using sum_le_sum (s:=univ) (fun i _ => ((V n).p w i).H_le)
  filter_upwards [he] with w hw
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hw] with n hn
  have ho : (V n).output w = U.output w := funext fun i => by rw [Policy.output,hn];rfl
  simp only [Policy.payoff,ho,hn]

namespace Model
open Labels Graph
variable {G : Graph} (M : Model G) (D : Scope) (U : ScanLaw G.E Bool)
    {r k s n : ℕ} {v u : G.V} {e f : G.E} {w z : Sample G.E} {P : Paint}


theorem plan_limit (hc : (M.frame P).Causal r U.θ) :
    ∃ B : ℕ → Plan, (∀ n, (B n).r = r) ∧ Tendsto
      (fun n => (M.byView (B n)).value M.bondEnergy) atTop (𝓝 (U.value M.bondEnergy)) := by
  choose B hr hh using M.plan_of_scan U hc
  refine ⟨B,hr,?_⟩
  rw [← U.lift_value _ _ hc]
  apply Policy.converge
  have ha : ∀ᵐ w ∂labels G.E, (∀ e, UnitProb (w.1 e)) ∧ Function.Injective w.1 :=
    (measurePreserving_fst (ν:=cube G.E)).quasiMeasurePreserving.ae
      (all_in.and distinct)
  filter_upwards [ha] with w hw
  filter_upwards [clear_eventually U P w hw.1 hw.2] with n hn
  exact hh n w hn

theorem plan_close (hc : (M.frame P).Causal r U.θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Plan, B.r = r ∧
      (U.value M.bondEnergy - M.normSum) / G.n ≤ M.normalized (M.byView B) + δ := by
  obtain ⟨B,hr,hh⟩ := M.plan_limit U hc
  have ht := (hh.sub_const M.normSum).div_const G.n
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht δ hδ).exists
  rw [Real.dist_eq,abs_lt] at hn
  exact ⟨B n,hr n,by unfold normalized;linarith only [hn.1]⟩

end Model
end
end Bethe
