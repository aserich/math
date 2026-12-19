module
public import Robustness.Optimum
public import Robustness.Octahedron
public import Robustness.PrismUnique

@[expose] public section
noncomputable section
open RowLP.Optimum MultiView.Many Matrix ProbabilityTheory

namespace RowLP.Prism

def covariance := Common.equi V (Fin 6) (1/4)
def modelScore := Statement.score covariance data

theorem spectrum_covariance :
    spectrum ℝ covariance = {3/4,3/2} := by
  rw [covariance, Common.spectrum_eq]
  norm_num [V]

theorem values :
    relaxed modelScore = 9 ∧ partitioned modelScore = 8 ∧ discrete 0 modelScore = 8 := by
  rw [modelScore,covariance,Common.score_eq]
  refine exact_triple _ distinct_optima (inverse order) ?_
  rw [realization,← value_inv order,plan_inverse,value,eval_truth]
  have hv : (∑ i : I, tally (reindex order (MultiView.Many.diag i))) = 8 := by decide
  unfold plan
  simp_rw [pair_sum]
  exact_mod_cast hv

theorem fractional_optimum {z : Tuple V I → ℝ} (hz : Rows z) :
    value modelScore z = relaxed modelScore ↔ z = fractional := by
  rw [values.1,modelScore,covariance,Common.score_eq]
  refine ⟨unique hz,fun h => ?_⟩
  rw [h,realization,attains]

theorem gaussian_gap :
    0 < stdGaussian (EuclideanSpace ℝ (Input V I (Fin 6))) {x |
      let w := Statement.score covariance (synth I covariance *ᵥ x.ofLp)
      partitioned w < relaxed w ∧ discrete 0 w < relaxed w} := by
  have hc : covariance.PosDef := Common.equi_pos (by norm_num) (by norm_num [V])
  apply positive_gap 0 hc data
  change partitioned modelScore < relaxed modelScore
  rw [values.1,values.2.1]
  norm_num

end RowLP.Prism

namespace RowLP.Separation

def covariance := Common.equi V (Fin 6) (1/4)
def modelScore := Statement.score covariance data

theorem spectrum_covariance :
    spectrum ℝ covariance = {3/4,7/4} := by
  rw [covariance, Common.spectrum_eq]
  norm_num [V]

theorem values :
    relaxed modelScore = 18 ∧ partitioned modelScore = 16 ∧ discrete 0 modelScore = 16 := by
  rw [modelScore,covariance,Common.score_eq]
  refine exact_triple _ distinct_optima (inverse order) ?_
  rw [realization,← value_inv order,plan_inverse,value,eval_truth]
  have hv : (∑ i : I, tally (reindex order (MultiView.Many.diag i))) = 16 := by decide
  unfold plan
  simp_rw [pair_sum]
  exact_mod_cast hv

theorem fractional_optimum {z : Tuple V I → ℝ} (hz : Rows z) :
    value modelScore z = relaxed modelScore ↔ z = fractional := by
  rw [values.1,modelScore,covariance,Common.score_eq]
  refine ⟨unique hz,fun h => ?_⟩
  rw [h,realization,attains]

theorem gaussian_gap :
    0 < stdGaussian (EuclideanSpace ℝ (Input V I (Fin 6))) {x |
      let w := Statement.score covariance (synth I covariance *ᵥ x.ofLp)
      partitioned w < relaxed w ∧ discrete 0 w < relaxed w} := by
  have hc : covariance.PosDef := Common.equi_pos (by norm_num) (by norm_num [V])
  apply positive_gap 0 hc data
  change partitioned modelScore < relaxed modelScore
  rw [values.1,values.2.1]
  norm_num

end RowLP.Separation

