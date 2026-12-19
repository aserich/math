module
public import ModuleSAT.Cavity

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

theorem exp_negative (ha : 0 ≤ a) : exp (-a) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)

theorem exp_between (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-a) - exp (-b)| ≤ |a-b| := by
  have hh {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : exp (-x) - exp (-y) ≤ y - x := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
    rw [← Real.exp_add,show -x + (x-y) = -y by ring] at he
    linarith [mul_le_mul_of_nonneg_left (exp_negative hx) (sub_nonneg.mpr h)]
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hh ha h]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
    abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [hh hb h]

theorem exp_quad (ha : 0 ≤ a) : |1 - a - exp (-a)| ≤ a^2 := by
  rw [abs_of_nonpos (by linarith [Real.add_one_le_exp (-a)])]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  nlinarith [Real.add_one_le_exp (-a)]

theorem pow_exp (ha : 0 ≤ a) (hb : a ≤ 1) (m : ℕ) :
    |(1-a)^m - exp (-(m*a))| ≤ a^2 * m := by
  rw [← mul_neg,Real.exp_nat_mul]
  have hh : max |1-a| |exp (-a)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hb),abs_of_pos (Real.exp_pos _)]
    exact max_le (sub_le_self _ ha) (exp_negative ha)
  exact (abs_pow_sub_pow_le _ _ _).trans ((mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hh)).trans
      (mul_le_mul_of_nonneg_right (exp_quad ha) (by positivity)))

def predict (w : Marks G F k) (t : ℝ) (S : AddSubgroup G) (μ : Law G) :=
  exp (-(t * hazards w S μ))

theorem predict_eq (w : Marks G F k) (ht : 0 ≤ t) (S : AddSubgroup G) (μ : Law G) :
    predict w t S μ = alive S (update w t 0 μ) := by
  rw [alive,update,site_above (rates_nn w ht le_rfl _),rates,zero_add,charge_scale]
  rfl

theorem predict_tame (w : Marks G F k) (ht : 0 ≤ t) (S : AddSubgroup G) :
    Tame (predict w t S) (1+t*(k*(k+1:ℝ))) := by
  refine ⟨by positivity,fun μ => ?_,?_⟩
  · rw [predict,abs_of_pos (Real.exp_pos _)]
    exact (exp_negative (mul_nonneg ht (hazards_bounds w S μ).1)).trans
      (le_add_of_nonneg_right (by positivity))
  intro μ ν b h
  apply le_trans (exp_between (mul_nonneg ht (hazards_bounds w S μ).1)
    (mul_nonneg ht (hazards_bounds w S ν).1))
  rw [← mul_sub,abs_mul,abs_of_nonneg ht]
  linarith [mul_le_mul_of_nonneg_left ((hazards_tame w S).close h) ht,h.nn]

def approxError (k n m : ℕ) (t : ℝ) :=
  (qn n * k)^2 * m + |m * qn n - t| * k

theorem predict_bound (w : Marks G F k) (ht : 0 ≤ t) (S : AddSubgroup G)
    (hn : k ≤ n+1) (m : ℕ) (μ : Law G) :
    |satFactor w S n μ ^ m - predict w t S μ| ≤ approxError k n m t := by
  have hu := hazards_bounds w S μ
  have hp := mul_nonneg (qn_pos n).le hu.1
  have he := pow_exp hp (sub_nonneg.mp (satFactor_bounds w S hn μ).1) m
  rw [← mul_assoc] at he
  have hh := exp_between (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
    (qn_pos n).le) hu.1) (mul_nonneg ht hu.1)
  rw [← sub_mul,abs_mul,abs_of_nonneg hu.1] at hh
  refine (abs_sub_le _ _ _).trans (add_le_add (he.trans ?_) (hh.trans ?_))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp
      (mul_le_mul_of_nonneg_left hu.2 (qn_pos n).le) _) (by positivity)
  exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)

end
end ModuleSAT

