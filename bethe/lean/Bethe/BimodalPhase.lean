module
public import Bethe.BimodalUpper
public import Bethe.GWContraction

@[expose] public section
namespace Bethe.Bimodal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW
variable {w : ℝ}

theorem subcritical (hw : 0 ≤ w) (hs : w ≤ 33/25) :
    law.offspring * ENNReal.ofReal (ResponseBound.rate 2 w) < 1 := by
  rw [Data.offspring,offspring,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (ResponseBound.multiplier hw hs)

theorem no_other_law (hw : 0 ≤ w) (hs : w ≤ 33/25) {ξ : Law}
    (h : (law.activity hw).R 2 ξ = ξ.μ) : ξ = quiet := by
  apply law.only_quiet hw (by norm_num) _ (subcritical hw hs) h
  rw [Data.offspring,offspring];exact ENNReal.ofReal_ne_top

theorem no_excess (hw : 0 ≤ w) (hs : w ≤ 33/25) :
    (law.activity hw).limitTree.bethe 2 = (law.activity hw).limitTree.B₀ 2 := by
  apply law.still hw (by norm_num) _ (subcritical hw hs)
  rw [Data.offspring,offspring];exact ENNReal.ofReal_ne_top

/-- The non-regular example has a strictly positive threshold,
strictly below the linear-instability point. -/
theorem transition_interval :
    ENNReal.ofReal (33/25) ≤ law.thresholdWeight 2 ∧
    law.thresholdWeight 2 < ENNReal.ofReal (43/30) ∧
    ENNReal.ofReal (43/30) < ENNReal.ofReal (13/9) := by
  have hw : (0:ℝ) ≤ 33/25 := by norm_num
  exact ⟨(law.phase hw (by norm_num)).mp (no_excess hw le_rfl),strictly_before⟩

end
end Bethe.Bimodal
