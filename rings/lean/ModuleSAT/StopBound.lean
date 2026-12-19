module
public import ModuleSAT.Occupied

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {Z Z' : Batch G F k n m} {M' N' D' : ℕ → ℕ} {H J : AddSubgroup F}

theorem choose_weight (m j : ℕ) (hx : 0 ≤ a) :
    (m.choose j:ℝ) * a^j ≤ exp (m*a) := by
  apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j m) (pow_nonneg hx j)).trans
  rw [div_mul_eq_mul_div,← mul_pow]
  exact Real.pow_div_factorial_le_exp _ (by positivity) j

theorem half_count (hk : 3 ≤ k) (hv : l ≤ k*j/2) (ha : 0 ≤ a) (hu : a ≤ 1) :
    a ^ (k*j-l) ≤ (a * √a)^j := by
  have hh : 3*j ≤ 2*(k*j-l) := by have : 3*j ≤ k*j := Nat.mul_le_mul_right j hk;omega
  calc
    _ = √a ^ (2*(k*j-l)) := by rw [pow_mul,Real.sq_sqrt ha]
    _ ≤ √a ^ (3*j) := pow_le_pow_of_le_one (by positivity) (Real.sqrt_le_one.mpr hu) hh
    _ = _ := by rw [pow_mul,show (3:ℕ) = 2+1 from rfl,pow_succ,Real.sq_sqrt ha]

def stopFactor (k : ℕ) (t : ℝ) := exp t * (exp k * k * √(k:ℝ))

theorem stop_factor_pos (hk : 3 ≤ k) (t : ℝ) : 0 < stopFactor k t := by
  have : 0 < k := by omega
  unfold stopFactor
  positivity

theorem squeezed_slots (hk : 3 ≤ k) (hv : l ≤ k*j/2) (hn : 0 < n) (hu : k*j ≤ n) :
    (n.choose l:ℝ) * (l / (n:ℝ)) ^ (k*j) ≤
      ((j / (n:ℝ)) * (exp k * k * √(k:ℝ)) * √(j / (n:ℝ))) ^ j := by
  let r := (k:ℝ) * (j / (n:ℝ))
  have hr : r ≤ 1 := by
    rw [show r = (↑(k*j):ℝ)/n by rw [Nat.cast_mul,mul_div_assoc]]
    exact div_le_one_of_le₀ (by exact_mod_cast hu) (by positivity)
  have hl : l / (n:ℝ) ≤ r := by
    unfold r
    rw [← mul_div_assoc,← Nat.cast_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show l ≤ k*j by omega)) (by positivity)
  have hx : (n.choose l:ℝ) * (l / (n:ℝ))^l ≤ exp k ^ j := by
    refine (choose_weight _ _ (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),mul_comm]
    exact_mod_cast (show l ≤ k*j by omega)
  have hb := (pow_le_pow_left₀ (by positivity) hl (k*j-l)).trans
    (half_count hk hv (by positivity) hr)
  calc
    _ = ((n.choose l:ℝ) * (l / (n:ℝ))^l) * (l / (n:ℝ))^(k*j-l) := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
    _ ≤ exp k ^ j * (r * √r)^j := mul_le_mul hx hb (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow];congr 1;unfold r;rw [Real.sqrt_mul (by positivity)];ring

theorem stop_bound [NeZero n] (w : Marks G F k) (hk : 3 ≤ k)
    (hm : (m:ℝ) ≤ t * n) (hu : k*j ≤ n) :
    chance (draws w n m) (SmallSet j) ≤ (stopFactor k t * √(j / (n:ℝ))) ^ j := by
  have hn := NeZero.pos n
  have hx : (m.choose j:ℝ) * (j / (n:ℝ))^j ≤ exp t ^ j := by
    refine (choose_weight _ _ (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (stop_count w m (by omega : k*j/2 ≤ n)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (squeezed_slots hk le_rfl hn hu)
    (Nat.cast_nonneg _)) ?_
  unfold stopFactor
  conv_lhs => rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc]
  conv_rhs => rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)

end
end ModuleSAT

