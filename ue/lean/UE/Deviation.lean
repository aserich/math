module
public import UE.ColorCount

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}
variable {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
  {z : V → A} {d : Market k} {r' : Link m k → C} {P : Fin m → Row A k → Prop}

theorem root_gap (hp : 0 ≤ p) (ht : 0 < t) :
    (√p-√t)^2 ≤ p*log p - p*log t + t - p := by
  rcases hp.eq_or_lt with he|he
  · rw [← he]
    simp [sq_sqrt ht.le]
  have hu := logBudget hp (mul_pos (sqrt_pos.mpr he) (sqrt_pos.mpr ht))
  rw [log_mul (by positivity) (by positivity),log_sqrt hp,log_sqrt ht.le] at hu
  linarith only [hu,sq_sqrt hp,sq_sqrt ht.le]

omit [DecidableEq A] in
theorem root_diff (P Q : UE.Dist A) :
    diff P Q ^ 2 ≤ 4 * (∑ a, (√(P a) - √(Q a))^2) := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => |√(P i)-√(Q i)|)
    (fun i => √(P i)+√(Q i))
  have he (a) : |√(P a)-√(Q a)| * (√(P a)+√(Q a)) = |P a - Q a| := by
    conv_lhs => rhs; rw [← abs_of_nonneg (by positivity : 0 ≤ √(P a)+√(Q a))]
    rw [← abs_mul,mul_comm (_-_) (_+_),← sq_sub_sq,sq_sqrt (P.nn _),sq_sqrt (Q.nn _)]
  simp_rw [he,sq_abs] at hc
  refine hc.trans ?_
  rw [mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hh (i) : (√(P i)+√(Q i))^2 ≤ 2*(P i + Q i) := by
    linarith only [sq_nonneg (√(P i)-√(Q i)),sq_sqrt (P.nn i),sq_sqrt (Q.nn i)]
  refine (sum_le_sum (s := univ) (fun i _ => hh i)).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,P.one,Q.one]
  norm_num

omit [DecidableEq A] in
theorem diff_entropy [Nonempty A] (P : UE.Dist A) :
    diff P (uniformLaw A) ^ 2 / 4 ≤
      log (Fintype.card A) + ∑ a, P a * log (P a) := by
  let Q := uniformLaw A
  refine le_trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    ((root_diff P Q).trans_eq (mul_comm ..))) ?_
  have h (a) : 0 < Q a := (inv_pos.mpr (by positivity : (0:ℝ) < Fintype.card A))
  have he := sum_le_sum (s := univ) (fun i _ => root_gap (P.nn i) (h i))
  refine he.trans_eq ?_
  have hl (a) : log (Q a) = -log (Fintype.card A) := Real.log_inv _
  simp only [hl,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,Dist.one]
  ring

variable [Nonempty A] [Nonempty V]

def skew (z : V → A) := diff (empirical z) (uniformLaw A)

omit [DecidableEq V] [DecidableEq A] in
theorem skew_nn (z : V → A) : 0 ≤ skew z := diff_nn _ _

omit [DecidableEq V] [Nonempty A] in
theorem deficit_hist (z : V → A) :
    deficit (hist z) = (log (Fintype.card A) +
      (∑ a, empirical z a * log (empirical z a))) * Fintype.card V := by
  have he (a) : empirical z a * log (empirical z a) * Fintype.card V =
      (hist z a:ℝ) * log (hist z a) - hist z a * log (Fintype.card V) := by
    rw [mul_right_comm,empirical_count,empirical_apply]
    by_cases h : hist z a = 0
    · simp [h]
    rw [log_div (by positivity) (by positivity),mul_sub]
  rw [deficit,entropy,hist_total,add_mul,Finset.sum_mul]
  simp only [he,sum_sub_distrib,← Finset.sum_mul,← Nat.cast_sum]
  have hh : ∑ a, hist z a = Fintype.card V := hist_total z
  rw [hh]
  ring

omit [DecidableEq V] in
theorem deficit_lower (z : V → A) : skew z ^ 2 / 4 * Fintype.card V ≤ deficit (hist z) := by
  rw [deficit_hist]
  exact mul_le_mul_of_nonneg_right (diff_entropy _) (by positivity)

end
end UE

