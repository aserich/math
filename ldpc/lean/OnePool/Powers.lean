module
public import OnePool.Bits

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]

theorem input_moment (I : Finset (Fin k)) (μ : Fin k → Belief) (n : ℕ) :
    inputs μ (fun p => mon n (prediction I p)) = ∏ i ∈ I, moment (μ i) n := by
  let f := fun (i : Fin k) (p : Bias) => if i ∈ I then mon n (mag p) else 1
  have hc (i) : Continuous (f i) := by
    by_cases h : i ∈ I
    · simpa only [f,h,ite_true] using (show Continuous fun p => mon n (mag p) from mag_ct.pow _)
    simp only [f,h,ite_false,continuous_const]
  have he : (fun p => mon n (prediction I p)) = fun p => ∏ i, f i (p i) := by
    funext p
    rw [prediction,mon,← prod_pow]
    exact restricted_product I (fun x => mon n (mag x)) p
  rw [he,inputs,split_product (fun i => av_mean (μ i)) f hc,
    restricted_product I (fun u => moment u n)]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h,f,moment]

/-- The expected check divergence, with the reliability exposed. -/
def info (I : Finset (Fin k)) (z : ℝ) (μ : Fin k → Belief) :=
  inputs μ (fun p => divFair (z * prediction I p))

theorem info_series (I : Finset (Fin k)) (μ : Fin k → Belief) (hz : |a| ≤ 1) :
    HasSum (fun n => (coeff n * mon n a) * ∏ i ∈ I, moment (μ i) n) (info I a μ) := by
  have hc := (continuous_const (y := a)).mul (prediction_ct I)
  have he (p : Fin k → Bias) : |a * prediction I p| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (prediction_bound I p)
  refine (averaged (inputs_mean μ) hc he).congr_fun fun n => ?_
  rw [← input_moment I μ n,mul_assoc]
  simp only [mon,Pi.mul_apply,mul_pow]
  rw [(inputs_mean μ).left _ (f := fun p => prediction I p ^ (2*(n+1))) ((prediction_ct I).pow _)]


end
end OnePool
