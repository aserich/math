module
public import Extremes.Minimum

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


def fidelity (x : ℝ) := 1 - √(1-x^2)

theorem fid_ct : Continuous fidelity :=
  continuous_const.sub ((continuous_const.sub (continuous_id.pow 2)).sqrt)

theorem fid_nn (x : ℝ) : 0 ≤ fidelity x := by
  apply sub_nonneg.mpr
  rw [← sqrt_one]
  simpa only [sqrt_one] using sqrt_le_sqrt (show 1-x^2 ≤ 1 by linarith [sq_nonneg x])

theorem fid_mag (x : Dist Bool) : fidelity (mag x) = 1 - spread x := by rw [fidelity,spread_eq]

theorem fid_times {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    fidelity x * fidelity y ≤ fidelity (x*y) := by
  let A := √(1-x^2)
  let B := √(1-y^2)
  have ha : 0 ≤ A := sqrt_nonneg _
  have hb : 0 ≤ B := sqrt_nonneg _
  have ua : 0 ≤ 1-A := fid_nn x
  have ub : 0 ≤ 1-B := fid_nn y
  have ea : A^2 = 1-x^2 :=
    sq_sqrt (sub_nonneg.mpr (by nlinarith [abs_le.mp hx]))
  have eb : B^2 = 1-y^2 :=
    sq_sqrt (sub_nonneg.mpr (by nlinarith [abs_le.mp hy]))
  have ht : 1 - (x*y)^2 = A^2 + B^2 - A^2*B^2 := by rw [ea,eb];ring
  change (1-A) * (1-B) ≤ 1-√(1-(x*y)^2)
  rw [le_sub_comm,Real.sqrt_le_iff]
  constructor
  · nlinarith [mul_nonneg ha ub]
  · rw [ht]
    linarith only [show 0 ≤ 2*A*B*(1-A)*(1-B) by positivity]

theorem abs_many {I : Type} {v : I → ℝ} (hv : ∀ i, |v i| ≤ 1) (S : Finset I) :
    |∏ i ∈ S, v i| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hv i)

theorem fid_product {I : Type} {v : I → ℝ} (hv : ∀ i, |v i| ≤ 1) (S : Finset I) :
    ∏ i ∈ S, fidelity (v i) ≤ fidelity (∏ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fidelity]
  | @insert j S hj ih =>
    rw [prod_insert hj,prod_insert hj]
    exact (mul_le_mul_of_nonneg_left ih (fid_nn _)).trans (fid_times (hv j) (abs_many hv S))

theorem bias (μ : Trial Bool) :
    av μ (fun x => fidelity (mag x)) = 1 - av μ spread := by
  simp only [fid_mag,av_sub μ continuous_const spread_ct,(av_mean μ).const]

end
end Selection.Extremes
