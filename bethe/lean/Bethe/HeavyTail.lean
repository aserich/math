module
public import Bethe.PaperPercolation
public import Bethe.GWActivity

@[expose] public section
namespace Bethe.HeavyTail
noncomputable section
open Bethe.GW
open Finset Real Filter Topology MeasureTheory
open scoped ENNReal Classical

/-! Corollary 9a on an explicit degree law. Put mass (3/4)4⁻ⁿ at degree
2ⁿ. Its mean is 3/2 and each atom contributes 3/4 to the second moment.
The last theorem has only the numerical hypotheses on q and w. -/

def coeff (n : ℕ) := ENNReal.ofReal ((3/4:ℝ)*(1/4:ℝ)^n)

def site (n : ℕ) : Site 0 := (2^n,⟨0,le_rfl,le_rfl⟩)

def sites : Measure (Site 0) := Measure.sum fun n => coeff n • Measure.dirac (site n)

theorem series {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    ∑' n : ℕ, ENNReal.ofReal (3/4 * r^n) = ENNReal.ofReal (3/4 * (1-r)⁻¹) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one hr hu).mul_left (3/4)),
    tsum_mul_left,tsum_geometric_of_lt_one hr hu]

instance : IsProbabilityMeasure sites := by
  constructor
  rw [sites,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one,coeff]
  rw [series (by norm_num) (by norm_num)]
  norm_num

theorem moment (k : ℕ) :
    (∫⁻ s, (s.1:ℝ≥0∞)^k ∂sites) =
      ∑' n : ℕ, ENNReal.ofReal (3/4 * ((1/4:ℝ)*2^k)^n) := by
  rw [sites,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,coeff]
  change ENNReal.ofReal _ * ((↑((2:ℕ)^n):ℝ≥0∞)^k) = _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [mul_pow,mul_assoc,← pow_mul,← pow_mul,Nat.mul_comm n k]

theorem first : (∫⁻ s, (s.1:ℝ≥0∞) ∂sites) = ENNReal.ofReal (3/2) := by
  have h := moment 1
  simp only [pow_one] at h
  rw [h,series (by norm_num) (by norm_num)]
  norm_num

theorem infinite : (∫⁻ s, (s.1:ℝ≥0∞)^2 ∂sites) = ∞ := by
  rw [moment,show (1/4:ℝ)*2^2 = 1 by norm_num]
  simp only [one_pow,mul_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

def raw : Data 0 where
  cap := le_rfl
  sites := sites
  weights := Measure.dirac ⟨0,le_rfl,le_rfl⟩
  finite := by
    refine ⟨(meas_discrete (fun i : ℕ => (i:ℝ)) measurable_fst).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast,first]
    exact ENNReal.ofReal_lt_top

theorem mean : raw.mean = 3/2 :=
  (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => Nat.cast_nonneg _))
    (by norm_num)).mp (raw.finite_first.symm.trans first)

instance : raw.Positive := ⟨by rw [mean]; norm_num⟩

/-- At every positive weight the pressure strictly exceeds the
zero-message value throughout 1 < q < 2. -/
theorem strict {w c : ℝ} (hw : 0 < w) (hc : 0 < c) (hu : c < 1) :
    let L := (raw.activity hw.le).rooted hc
    (Net.Bond.base L : EReal) < Paper.B hc L.μ := by
  refine (Paper.threshold hc (raw.activity hw.le)
    (raw.zero_site hw.le) (raw.one_weight hw.le) hu hw.le).2 hw ?_
  rw [← (raw.clear_law hw.le).map_eq,lintegral_map
    ((meas_discrete (fun n : ℕ => (n:ℝ≥0∞)^2) measurable_fst)) (Data.clear_m _)]
  exact infinite

end
end Bethe.HeavyTail
