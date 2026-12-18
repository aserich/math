module
public import UE.Endpoint
public import UE.Smooth

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {V E J S C A : Type}
  [Fintype V] [Fintype E] [Fintype J] [Fintype S] [Fintype C] [Fintype A]
  [DecidableEq V] [DecidableEq E] [DecidableEq J] [Nonempty A]

/-- Total divergence from uniform in the type h, multiplied by the sample size. -/
def deficit (h : A → ℕ) : ℝ :=
  (total h : ℝ) * log (Fintype.card A) - entropy h

def wiringRatio (m : C × A → ℕ) : ℝ :=
  ∏ j : C, ((∏ a : A, ((m (j,a)).factorial : ℝ)) /
                    (total (fun a => m (j,a))).factorial)

omit [Nonempty A] in
theorem wiringExp (m : C × A → ℕ) :
    wiringRatio m = exp (-(∑ j : C, logMulti (fun a => m (j,a)))) := by
  unfold wiringRatio logMulti logFact
  rw [← Finset.sum_neg_distrib, exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  simp_rw [neg_sub, exp_sub, exp_sum,
    exp_log (Nat.cast_pos.mpr (Nat.factorial_pos _))]

/-- The finite conditional profile bound. The left side is the expected number
    contributed by this choice of counts for uniform within-class bijections.
    The final two terms in the exponent are explicit polynomial losses. -/
theorem allocation {U B : Type} [Fintype U] [Fintype B]
    (v : S → V) (c : S → C) (d : E × J → C) (w : C → ℝ)
    (hw : ∀ a, 0 ≤ w a) (unitw : ∀ e, ∑ j, w (d (e,j)) = 1)
    (matchw : ∀ f : C → ℝ, ∑ s, f (c s) = ∑ p, f (d p))
    (b : ℝ) (hb : b ≤ 1)
    (P : E → (J → A) → Prop) (fee : E → ℝ) (h : ∀ e, Charged (P e) (fee e))
    (X : U → V → A) (Y : B → E → J → A)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (ok : ∀ y e, P e (Y y e))
    (n : A → ℕ) (m : C × A → ℕ)
    (ht : total n = Fintype.card V)
    (hX : ∀ x, Counts (X x) n)
    (hm : ∀ x, Counts (fun s => (c s, X x (v s))) m)
    (hY : ∀ y, Counts (fun p : E × J => (d p, Y y p.1 p.2)) m) :
    (Fintype.card U : ℝ) * Fintype.card B * wiringRatio m ≤
       exp (((Fintype.card V : ℝ) - Fintype.card E) * log (Fintype.card A)
         - (1-b) * deficit n + excess v c w b * log (Fintype.card A)
         + (1-b) * Fintype.card A + (∑ j : C, error (fun a => m (j,a))) + ∑ e, fee e) := by
  let r (j : C) := smooth (fun a => m (j,a))
  have hC := profiles v c d w hw unitw matchw (smooth n) (smoothCode n)
    r (fun j => smoothCode _) b hb P fee h X Y hx hy ok n m hX hm hY
  rw [wiringExp]
  apply (mul_le_mul_of_nonneg_right hC (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp, Fintype.sum_prod_type]
  have hS := mul_le_mul_of_nonneg_left (smoothBound n) (sub_nonneg.mpr hb)
  have hM := Finset.sum_le_sum (s := univ) (fun j (_ : j ∈ (univ : Finset C)) =>
    smoothFactor (fun a => m (j,a)))
  rw [sum_add_distrib] at hM
  unfold deficit
  rw [ht]
  unfold r
  dsimp only at *
  linarith

end
end UE

