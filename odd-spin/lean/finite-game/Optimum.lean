import ThermalCSP

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace CSP

open Counts Bulk Fusion

variable {κ : Type} {p n : ℕ}

variable [Fintype κ] [Nonempty κ]

/-- Supremum over positive inverse temperatures of the game with uniform prior. -/
def solution (F : Table κ p) (d : ℝ≥0) : ℝ :=
  ⨆ b : Ioi (0 : ℝ), gameValue d (trialTable (scaled b F)) / b.val

variable {F : Table κ p} {d : ℝ≥0} {β : ℝ}

lemma solution_bracket (h : Admissible F) (hd : 0 < d) (hβ : 0 < β) :
    gameValue d (trialTable (scaled β F)) / β ≤ solution F d ∧
    solution F d ≤ gameValue d (trialTable (scaled β F)) / β + Real.log 2 / β := by
  let v := fun b : Ioi (0:ℝ) => gameValue d (trialTable (scaled b.val F))/b.val
  let t := gameValue d (trialTable (scaled β F)) / β + Real.log 2 / β
  have hv (b : Ioi (0:ℝ)) : v b ≤ t := by
    refine le_of_tendsto_of_tendsto ((literal_formula (scaled b.val F) hd).2.2.div_const _)
      (((literal_formula (scaled β F) hd).2.2.div_const _).add_const _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (thermal_bound h d b.property hn).1.trans
      (thermal_bound h d hβ hn).2
  have hb : BddAbove (range v) := ⟨t,by rintro _ ⟨b,rfl⟩; exact hv b⟩
  let : Nonempty (Ioi (0:ℝ)) := ⟨⟨β,hβ⟩⟩
  exact ⟨le_ciSup hb ⟨β,hβ⟩, ciSup_le hv⟩

theorem frozen_game (h : Admissible F) (hd : 0 < d) :
    Tendsto (fun β : ℝ => gameValue d (trialTable (scaled β F))/β) atTop (𝓝 (solution F d)) := by
  have he := (tendsto_const_nhds (x:=Real.log 2)).div_atTop (tendsto_id (α:=ℝ))
  have hl := he.const_sub (solution F d)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact sub_le_iff_le_add.mpr (solution_bracket h hd hβ).2
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact (solution_bracket h hd hβ).1

theorem energy_game (h : Admissible F) (hd : 0 < d) :
    Tendsto (fun n => extensive F d n/n) atTop (𝓝 (solution F d)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hv⟩ := ((eventually_gt_atTop 0).and
      ((frozen_game h hd).eventually (lt_mem_nhds ha))).exists
    filter_upwards [eventually_gt_atTop 0,
      ((literal_formula (scaled b F) hd).2.2.div_const b).eventually (lt_mem_nhds hv)] with n hn ht
    exact ht.trans_le (thermal_bound h d hb hn).1
  · intro a ha
    have hu := (frozen_game h hd).add
      ((tendsto_const_nhds (x:=Real.log 2)).div_atTop (tendsto_id (α:=ℝ)))
    rw [add_zero] at hu
    obtain ⟨b,hb,hv⟩ := ((eventually_gt_atTop 0).and (hu.eventually (gt_mem_nhds ha))).exists
    filter_upwards [eventually_gt_atTop 0,
      (((literal_formula (scaled b F) hd).2.2.div_const b).add_const (Real.log 2/b)).eventually
        (gt_mem_nhds hv)] with n hn ht
    exact (thermal_bound h d hb hn).2.trans_lt ht

/-- L¹ convergence, for every bounded table and either fixed or Poisson counts. -/
theorem max_csp (h : Admissible F) (hd : 0 < d) (fixed : Bool) :
    Tendsto (fun n => Ground.error fixed d n (Counts.bondLaw n p)
      (opt F) (solution F d)) atTop (𝓝 0) :=
  Ground.errors (α:=fun n => Counts.Bond (Labels κ p) n p)
    (fun n => Counts.bondLaw n p) (fun _ => opt F) (fun n => opt_regular n h)
    fixed (energy_game h hd)

#print axioms max_csp

end CSP


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
