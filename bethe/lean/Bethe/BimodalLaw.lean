module
public import Bethe.BimodalScalar
public import Bethe.GWCrossing

@[expose] public section
namespace Bethe.Bimodal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW
variable {w : ℝ}

def entry (n : ℕ) : Site 0 := (n,⟨0,le_rfl,le_rfl⟩)

/-- The marked root law. The activity will be set by Data.activity. -/
def sites : Measure (Site 0) :=
  ENNReal.ofReal (15/16) • Measure.dirac (entry 4) + ENNReal.ofReal (1/16) • Measure.dirac (entry 5)

instance : IsProbabilityMeasure sites := by
  constructor
  rw [sites,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    measure_univ,measure_univ,mul_one,mul_one,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem finite (f : Site 0 → ℝ) : Integrable f sites :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

theorem roots (f : Site 0 → ℝ) :
    (∫ s, f s ∂sites) = (15/16)*f (entry 4) + (1/16)*f (entry 5) := by
  rw [sites,integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    smul_eq_mul,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num)]

def law : Data 0 where
  cap := le_rfl
  sites := sites
  weights := Measure.dirac ⟨0,le_rfl,le_rfl⟩
  finite := finite _

theorem mass (s : Set ℕ) :
    law.sites {v | v.1 ∈ s} = (if 4 ∈ s then ENNReal.ofReal (15/16) else 0) +
      (if 5 ∈ s then ENNReal.ofReal (1/16) else 0) := by
  change sites _ = _
  rw [sites,add_apply,smul_apply,smul_apply,
    Measure.dirac_apply,Measure.dirac_apply]
  by_cases a : 4 ∈ s <;> by_cases b : 5 ∈ s <;> simp [Set.indicator,entry,a,b]

theorem mean : law.mean = 65/16 := by
  change (∫ s, (s.1:ℝ) ∂sites) = _
  rw [roots];norm_num [entry]

instance : law.Positive := ⟨by rw [mean]; norm_num⟩

theorem factorial : law.factorial = ENNReal.ofReal (25/2) := by
  change (∫⁻ s, (s.1:ℝ≥0∞)*↑(s.1-1) ∂sites) = _
  rw [sites,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac,lintegral_dirac,smul_eq_mul,smul_eq_mul]
  simp only [entry,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 15/16),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/16)]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem offspring :
    law.factorial / ENNReal.ofReal law.mean = ENNReal.ofReal (40/13) := by
  rw [mean,factorial,← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end
end Bethe.Bimodal
