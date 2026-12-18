module
public import UE.Code

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

/-- Elementary tangent bound, with the zero-mass convention. -/
theorem logBudget {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * log q ≤ p * log p + q - p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    linarith
  have ht := log_le_sub_one_of_pos (div_pos hq h)
  rw [log_div hq.ne' h.ne'] at ht
  have hs := mul_le_mul_of_nonneg_left ht h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ q h.ne'] at hs
  linarith

def logFact (n : ℕ) : ℝ := log n.factorial

theorem logFact_succ (n : ℕ) :
    logFact (n+1) = log ((n : ℝ)+1) + logFact n := by
  unfold logFact
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'

theorem fact_lo (n : ℕ) :
    n * log (n : ℝ) - n ≤ logFact n := by
  induction n with
  | zero => simp [logFact]
  | succ n ih =>
    rw [logFact_succ, Nat.cast_add, Nat.cast_one]
    have h := logBudget (p := n) (q := n+1) (by positivity) (by positivity)
    linarith

theorem fact_hi (n : ℕ) :
    logFact n ≤ ((n : ℝ) + 1) * log (n+1) - n := by
  induction n with
  | zero => simp [logFact]
  | succ n ih =>
    rw [logFact_succ, Nat.cast_add, Nat.cast_one]
    have h := logBudget (p := (n : ℝ)+1+1) (q := n+1) (by positivity) (by positivity)
    linarith

theorem fact_hi' (n : ℕ) :
    logFact n ≤ (n : ℝ) * log n - n + 1 + log ((n : ℝ) + 1) := by
  have h := logBudget (p := n) (q := n+1) (by positivity) (by positivity)
  linarith [fact_hi n]

variable {A : Type} [Fintype A]

def total (h : A → ℕ) : ℕ := ∑ a, h a

def entropy (h : A → ℕ) : ℝ :=
  total h * log (total h : ℝ) - ∑ a, (h a : ℝ) * log (h a : ℝ)

def logMulti (h : A → ℕ) : ℝ := logFact (total h) - ∑ a, logFact (h a)

def error (h : A → ℕ) : ℝ := Fintype.card A * (2 + log ((total h : ℝ)+1))

theorem entropyBound (h : A → ℕ) :
    entropy h + Fintype.card A ≤ logMulti h + error h := by
  have he : ∑ a, logFact (h a) ≤
      ∑ a, ((h a : ℝ) * log (h a : ℝ) - h a + 1 + log ((total h : ℝ) + 1)) := by
    apply sum_le_sum
    intro a _
    have hle : h a ≤ total h := single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ a)
    exact (fact_hi' _).trans (by
      apply add_le_add le_rfl
      apply log_le_log (by positivity)
      exact add_le_add (Nat.cast_le.mpr hle) le_rfl)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← Nat.cast_sum] at he
  rw [show ∑ x, h x = total h from rfl] at he
  unfold logMulti entropy error
  linarith [fact_lo (total h)]

end
end UE

