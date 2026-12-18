module
public import UE.Factorial

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A]

def smooth (h : A → ℕ) (a : A) : ℝ :=
  log ((total h : ℝ)+ Fintype.card A) - log ((h a : ℝ) + 1)

theorem smoothCode (h : A → ℕ) : Code (smooth h) := by
  have hs : (0 : ℝ) < total h + Fintype.card A := by
    have h0 : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hh : ∀ a, exp (log ((h a : ℝ) + 1)) = (h a : ℝ) + 1 := fun _ => exp_log (by positivity)
  unfold Code smooth
  simp_rw [neg_sub, exp_sub, exp_log hs,
    hh]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_add_distrib, ← Nat.cast_sum,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact (mul_inv_cancel₀ hs.ne').le

theorem smoothBound (h : A → ℕ) :
    (∑ a, (h a : ℝ) * smooth h a) ≤ entropy h + Fintype.card A := by
  have ht := logBudget (p := total h) (q := total h + Fintype.card A)
    (by positivity) (by
      have h0 : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
      positivity)
  have hh : (∑ a, (h a : ℝ) * log (h a)) ≤
      ∑ a, (h a : ℝ) * log ((h a : ℝ)+1) := by
    apply sum_le_sum
    intro a _
    by_cases h0 : h a = 0
    · simp [h0]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (by linarith)
  unfold smooth entropy
  simp_rw [mul_sub, sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [show ∑ a, h a = total h from rfl]
  linarith

theorem smoothFactor (h : A → ℕ) :
    (∑ a, (h a : ℝ) * smooth h a) ≤ logMulti h + error h :=
  (smoothBound h).trans (entropyBound h)

end
end UE

