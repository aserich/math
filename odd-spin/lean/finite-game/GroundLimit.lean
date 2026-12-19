import Frozen

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

/-- Supremum over positive inverse temperatures of the game with uniform prior. -/
def solution (p : ℕ) (d : ℝ≥0) : ℝ :=
  ⨆ b : Ioi (0 : ℝ), gameValue d (signedTable p b) / b.val

def satValue (p : ℕ) (d : ℝ≥0) := ((d:ℝ)+solution p d)/2

variable {d : ℝ≥0} {β : ℝ}

lemma solution_bracket (p : ℕ) (hd : 0 < d) (hβ : 0 < β) :
    gameValue d (signedTable p β) / β ≤ solution p d ∧
    solution p d ≤ gameValue d (signedTable p β) / β + Real.log 2 / β := by
  let v := fun b : Ioi (0:ℝ) => gameValue d (signedTable p b.val)/b.val
  let t := gameValue d (signedTable p β) / β + Real.log 2 / β
  have hv (b : Ioi (0:ℝ)) : v b ≤ t := by
    refine le_of_tendsto_of_tendsto ((signed_formula p hd b.val).2.div_const _)
      (((signed_formula p hd β).2.div_const _).add_const _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (thermal_bound (p:=p) d b.property hn).1.trans
      (thermal_bound (p:=p) d hβ hn).2
  have hb : BddAbove (range v) := ⟨t,by rintro _ ⟨b,rfl⟩; exact hv b⟩
  let : Nonempty (Ioi (0:ℝ)) := ⟨⟨β,hβ⟩⟩
  exact ⟨le_ciSup hb ⟨β,hβ⟩, ciSup_le hv⟩

theorem frozen_game (p : ℕ) (hd : 0 < d) :
    Tendsto (fun β : ℝ => gameValue d (signedTable p β)/β) atTop (𝓝 (solution p d)) := by
  have he := (tendsto_const_nhds (x:=Real.log 2)).div_atTop (tendsto_id (α:=ℝ))
  have hl := he.const_sub (solution p d)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact sub_le_iff_le_add.mpr (solution_bracket p hd hβ).2
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact (solution_bracket p hd hβ).1

theorem energy_game (p : ℕ) (hd : 0 < d) :
    Tendsto (fun n => extensive p d n/n) atTop (𝓝 (solution p d)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hv⟩ := ((eventually_gt_atTop 0).and
      ((frozen_game p hd).eventually (lt_mem_nhds ha))).exists
    filter_upwards [eventually_gt_atTop 0,
      ((signed_formula p hd b).2.div_const b).eventually (lt_mem_nhds hv)] with n hn ht
    exact ht.trans_le (thermal_bound d hb hn).1
  · intro a ha
    have hu := (frozen_game p hd).add
      ((tendsto_const_nhds (x:=Real.log 2)).div_atTop (tendsto_id (α:=ℝ)))
    rw [add_zero] at hu
    obtain ⟨b,hb,hv⟩ := ((eventually_gt_atTop 0).and (hu.eventually (gt_mem_nhds ha))).exists
    filter_upwards [eventually_gt_atTop 0,
      (((signed_formula p hd b).2.div_const b).add_const (Real.log 2/b)).eventually
        (gt_mem_nhds hv)] with n hn ht
    exact (thermal_bound (p:=p) d hb hn).2.trans_lt ht

#print axioms energy_game

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
