module
public import Erasure.Scalar

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {ε : Fin d → ℝ} {μ : Belief}
variable [NeZero k]

def atBit (v : Fin k → Fin d) (w : Fin k → Fin m)
    (ε : Fin d → ℝ) (i : Fin d) (x : ℝ) := ε i * missed w x ^ count v i

def billBit (v : Fin k → Fin d) (w : Fin k → Fin m)
    (ε : Fin d → ℝ) (μ : Belief) (i : Fin d) :=
  ε i * amount (fun n => missed w (loss μ n)^count v i) / log 2

def transmit (he : ∀ i, ε i ∈ Probability) := fun i => bec (he i)

theorem site_test (v : Fin k → Fin d) (w : Fin k → Fin m)
    (he : ∀ i, ε i ∈ Probability) (μ : Belief) (i : Fin d) :
    Falls (corners μ) (site v w (transmit he) μ i) (billBit v w ε μ i) := by
  let D := fun j => if i = v j then incoming w μ else skipObs
  let t := fun j n => if i = v j then missed w (loss μ n) else 1
  have hh (j) : TrialRule (corners μ) (D j) (t j) := by
    by_cases h : i = v j
    · simpa only [D,t,h,ite_true] using incoming_rule μ w
    simp only [D,t,h,ite_false]
    exact trial_skip _
  have hu := coded_stack (he i) hh
  have ht (n : ℕ) : (∏ j, t j n) = missed w (loss μ n)^count v i := by
    simp only [t,← prod_filter,prod_const,count,atCheck,eq_comm]
  simp_rw [ht] at hu
  exact ⟨div_le_div_of_nonneg_right hu.1 (log_nonneg (by norm_num)),
    fun h => congrArg (· / log 2) (hu.2 h)⟩

theorem bit_series (v : Fin k → Fin d) (w : Fin k → Fin m)
    (ε : Fin d → ℝ) (μ : Belief) (i : Fin d) :
    HasSum (fun n => coeff n / log 2 * atBit v w ε i (loss μ n)) (billBit v w ε μ i) := by
  have hr := (incoming_rule μ w).weight
  have hu : Weight (fun n => missed w (loss μ n)^count v i) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_weight (z := fun _ : Fin (count v i) => fun n => missed w (loss μ n)) fun _ => hr
  refine ((hu.sum.mul_left (ε i)).div_const (log 2)).congr_fun fun n => ?_
  unfold atBit
  ring

def checkCost (j : ℕ) (x : ℝ) :=
  1-(1-x)^j-j*x*(1-x)^(j-1)

omit [NeZero k] in
theorem checkCost_eq (j : ℕ) (x : ℝ) :
    -checkCost j x = ((j:ℝ)-1)*(1-(1-x)^j) - j*(1-(1-x)^(j-1)) := by
  cases j with
  | zero => simp [checkCost]
  | succ j => rw [checkCost,Nat.add_sub_cancel,pow_succ];ring

omit [NeZero k] in
theorem parity_series (μ : Belief) (j : ℕ) :
    HasSum (fun n => coeff n / log 2 * (1-(1-loss μ n)^j)) (h μ j) := by
  have he := info_series (univ : Finset (Fin j)) (common j μ) (show |(1:ℝ)| ≤ 1 by norm_num)
  rw [h_eq,parityEntropy]
  refine ((amount_unit.sub he).div_const (log 2)).congr_fun fun i => ?_
  simp only [common,prod_const,card_univ,Fintype.card_fin,show mon i 1 = 1 by simp [mon],
    loss,sub_sub_cancel]
  ring

omit [NeZero k] in
theorem cost_series (μ : Belief) (j : ℕ) :
    HasSum (fun n => coeff n / log 2 * (-checkCost j (loss μ n))) (adjust μ j) := by
  refine (((parity_series μ j).mul_left ((j:ℝ)-1)).sub
    ((parity_series μ (j-1)).mul_left (j:ℝ))).congr_fun fun i => ?_
  rw [checkCost_eq]
  ring


end
end OnePool.Erasure
