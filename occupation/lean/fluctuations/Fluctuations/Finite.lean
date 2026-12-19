module
public import Fluctuations.Prefix

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

variable {μ : Measure Paths} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem coord_prob (hμ : HasCounts μ d k h) (x : Fin L → ℕ) :
    (μ.map (takeFirst L)).real {x} = independent (means d k h L) x := by
  rw [Measure.real_def,Measure.map_apply (takeFirst_meas L) (measurableSet_singleton x)]
  exact hμ L x

theorem finite_sum (hμ : HasCounts μ d k h) (f : (Fin L → ℕ) → ℝ)
    (hs : Summable fun x => independent (means d k h L) x * ‖f x‖) :
    Integrable (fun ω => f (takeFirst L ω)) μ ∧
      (∫ ω, f (takeFirst L ω) ∂μ) = ∑' x, independent (means d k h L) x * f x := by
  let ν := μ.map (takeFirst L)
  have he (x : Fin L → ℕ) := coord_prob hμ x
  have ha : Integrable f ν := by
    rw [← Measure.sum_smul_dirac ν]
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    change Summable fun x => (μ.map (takeFirst L)).real {x} * ‖f x‖
    simp_rw [he]
    exact hs
  have hg := (takeFirst_meas L).aemeasurable (μ:=μ)
  refine ⟨(integrable_map_measure ha.1 hg).mp ha,?_⟩
  rw [← integral_map hg ha.1,integral_countable ha]
  simp only [ν,he,smul_eq_mul]

theorem finite_mean (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k)
    (t : Fin L → ℝ) (ht : ∀ i, 0 ≤ t i) (a : ℝ) :
    Integrable (fun ω => exp a * ∏ i : Fin L, t i ^ (takeFirst L ω i)) μ ∧
    (∫ ω, exp a * ∏ i : Fin L, t i ^ (takeFirst L ω i) ∂μ) =
      exp (a + ∑ i, (t i-1) * means d k h L i) := by
  have hx := independent_test (a:=means d k h L) (fun _ => intensity_nn hd hk _) ht
  let f (x : Fin L → ℕ) := exp a * ∏ i : Fin L, t i ^ x i
  have hf (x : Fin L → ℕ) : 0 ≤ f x :=
    mul_nonneg (exp_pos _).le (prod_nonneg fun i _ => pow_nonneg (ht i) _)
  have hh : HasSum (fun x => independent (means d k h L) x * f x)
      (exp (a + ∑ i, (t i-1) * means d k h L i)) := by
    rw [exp_add]
    exact (hx.mul_left (exp a)).congr_fun fun _ => mul_left_comm _ _ _
  have hm := finite_sum hμ f (by simpa only [Real.norm_of_nonneg (hf _)] using hh.summable)
  exact ⟨hm.1,hm.2.trans hh.tsum_eq⟩

end
end Occupy.Product
