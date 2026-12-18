module
public import UE.Centered

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {J A : Type} [DecidableEq J] [Fintype A] [Fintype J] [Nonempty A]

def accept (P : (J → A) → Prop) [DecidablePred P] (p : A → ℝ) : ℝ :=
  ∑ x : J → A, if P x then ∏ i, p (x i) else 0

/-- The near-uniform acceptance estimate for any finite arity.
    Neither positivity nor symmetry of the perturbation is required. -/
theorem acceptance {P : (J → A) → Prop} [DecidablePred P] (h : Complete P)
    (p : A → ℝ) (h1 : ∑ a, p a = 1) :
    |accept P p - (Fintype.card A : ℝ)⁻¹| ≤
      (∑ a, |p a - (Fintype.card A : ℝ)⁻¹|) ^ Fintype.card J := by
  let q := (Fintype.card A : ℝ)⁻¹
  let f (a : A) := p a - q
  have ht : (∑ x : J → A, ∏ i, p (x i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : J) (a : A) => p a)]
    simp [h1]
  have hb : (∑ x : J → A, delta P x * ∏ i, p (x i)) = accept P p - q := by
    unfold delta
    simp_rw [sub_mul, sum_sub_distrib, ← Finset.mul_sum, ht, mul_one]
    simp [accept, q, ite_mul]
  calc
    _ = |∑ x, delta P x * ∏ i, f (x i)| := by rw [← hb, centerAll h p]
    _ ≤ ∑ x, |delta P x * ∏ i, f (x i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : J → A, ∏ i, |f (x i)| := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, ← Finset.abs_prod]
      exact mul_le_of_le_one_left (abs_nonneg _) (deltaBound P x)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : J) (a : A) => |f a|)]
      simp [f,q]

/-- Two correlated solutions of the same constraint. -/
theorem pairAcceptance {P : (J → A) → Prop} (h : Complete P)
    [DecidablePred (doubled P)] (p : A × A → ℝ) (h1 : ∑ a, p a = 1) :
    |accept (doubled P) p - ((Fintype.card A : ℝ)^2)⁻¹| ≤
      (∑ a, |p a - ((Fintype.card A : ℝ)^2)⁻¹|) ^ Fintype.card J := by
  simpa [Fintype.card_prod, sq] using acceptance h.doubled_ok p h1

end
end UE

