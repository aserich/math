module

public import Capacity.Laws

/-!
Here μ and ν are laws of pre-parity posterior biases from the two
groups. The post-check quantities are expressed by the Shannon chain
rule. No finiteness, nonzero likelihood, or symmetry stipulation.
-/

@[expose] public section
namespace Capacity
noncomputable section

def uAfter (μ ν : Law) : ℝ := H μ + parityH μ ν 15 16 - parityH μ ν 16 16
def vAfter (μ ν : Law) : ℝ := H ν + parityH μ ν 16 15 - parityH μ ν 16 16
def totalCorrelation (μ ν : Law) : ℝ :=
  16*uAfter μ ν + 16*vAfter μ ν -
    (16*H μ + 16*H ν - parityH μ ν 16 16)

theorem uAfter_series (μ ν : Law) :
    HasSum (fun i ↦ coeff i * part (moment μ i) (moment ν i)) (uAfter μ ν) := by
  refine (((law_series μ).add (parityH_series μ ν 15 16)).sub
    (parityH_series μ ν 16 16)).congr_fun ?_
  intro i
  unfold part
  ring

theorem vAfter_series (μ ν : Law) :
    HasSum (fun i ↦ coeff i * part (moment ν i) (moment μ i)) (vAfter μ ν) := by
  refine (((law_series ν).add (parityH_series μ ν 16 15)).sub
    (parityH_series μ ν 16 16)).congr_fun ?_
  intro i
  unfold part
  ring

theorem totalCorrelation_series (μ ν : Law) :
    HasSum (fun i ↦ coeff i * tc (moment μ i) (moment ν i)) (totalCorrelation μ ν) := by
  refine ((((uAfter_series μ ν).mul_left 16).add ((vAfter_series μ ν).mul_left 16)).sub
    ((((law_series μ).mul_left 16).add ((law_series ν).mul_left 16)).sub
      (parityH_series μ ν 16 16))).congr_fun ?_
  intro i
  unfold part tc
  ring

/-- Two groups of sixteen, with irregular puncturing allowed. -/
theorem parity (μ ν : Law) {h : ℝ} (hh : 0 ≤ h)
    (hu : h ≤ 17/16*uAfter μ ν) (hc : 16/17*(1-uAfter μ ν) ≤ 1-h) :
    h + (1-h)*vAfter μ ν ≤ totalCorrelation μ ν := by
  have control : MomentControl (fun i ↦ moment μ i * moment ν i) := by
    have e : (fun i ↦ moment μ i * moment ν i) = moment (merge μ ν) :=
      funext (fun i ↦ (moment_merge μ ν i).symm)
    rw [e]
    exact moment_control _
  exact parity_series (moment_range μ) (moment_range ν) control
    (uAfter_series μ ν) (vAfter_series μ ν) (totalCorrelation_series μ ν) hh hu hc

end
end Capacity

