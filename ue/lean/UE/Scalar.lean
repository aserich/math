module
public import UE.Sweep

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ} {F G : ℕ → ℝ}

/-- The convex dual of the empty-bin contribution. -/
def price (p : ℝ) := p + (1-p)*log (1-p)

def Safe (k : ℕ) (c : ℝ) := c < 1 ∧ ∀ p : ℝ, p ∈ Set.Icc (0:ℝ) 1 → c*p^k ≤ price p

theorem exp_plane (hp : p < 1) (t : ℝ) :
    p*t - price p ≤ t - 1 + exp (-t) := by
  have hh : 0 < 1-p := sub_pos.mpr hp
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t-log (1-p))) hh.le
  rw [exp_sub,exp_log hh,mul_div_cancel₀ _ hh.ne'] at hu
  unfold price
  linarith

theorem price_nn (hp : p < 1) : 0 ≤ price p := by
  have hh := exp_plane hp 0
  rw [neg_zero,exp_zero] at hh
  linarith

theorem exp_touch (t : ℝ) :
    (1-exp (-t))*t - price (1-exp (-t)) = t - 1 + exp (-t) := by
  rw [price,sub_sub_cancel,log_exp]
  ring

theorem hit_upper (hn : 0 < n) (j : ℕ) :
    (1-(n:ℝ)⁻¹)^j ≤ exp (-((j:ℝ)/n)) := by
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := sub_nonneg.mpr (inv_le_one_of_one_le₀ hl)
  have he : 1-(n:ℝ)⁻¹ ≤ exp (-(n:ℝ)⁻¹) := by
    simpa [sub_eq_add_neg,add_comm] using add_one_le_exp (-(n:ℝ)⁻¹)
  rw [show -((j:ℝ)/n) = (j:ℝ) * -(n:ℝ)⁻¹ from by ring,exp_nat_mul]
  exact pow_le_pow_left₀ hp he j

theorem hit_lower (hn : 1 < n) (j : ℕ) :
    exp (-((j:ℝ)/(n-1))) ≤ (1-(n:ℝ)⁻¹)^j := by
  have hv : (1:ℝ) < n := by exact_mod_cast hn
  have ha : (0:ℝ) < n-1 := sub_pos.mpr hv
  have hb : (0:ℝ) < n := by positivity
  have hh := add_one_le_exp (n-1:ℝ)⁻¹
  have hl : exp (-(n-1:ℝ)⁻¹) ≤ 1 - (n:ℝ)⁻¹ := by
    rw [exp_neg,show 1-(n:ℝ)⁻¹ = ((n-1:ℝ)⁻¹+1)⁻¹ from by field_simp;ring]
    exact one_div_le_one_div_of_le (by positivity) hh |>.trans_eq (by simp) |>.trans' (by simp)
  rw [show -((j:ℝ)/(n-1)) = (j:ℝ)* -(n-1:ℝ)⁻¹ from by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hl j

theorem hit_plane (hn : 1 < n) (hp : p < 1) (j : ℕ) :
    p*j - n*price p - 1 ≤ j - (n:ℝ) + n * (1-(n:ℝ)⁻¹)^j := by
  have hv : (1:ℝ) < n := by exact_mod_cast hn
  have ha : (0:ℝ) < n-1 := sub_pos.mpr hv
  have hb := mul_le_mul_of_nonneg_left (exp_plane hp (j/(n-1))) ha.le
  have hc := mul_le_mul_of_nonneg_left (hit_lower hn j) (Nat.cast_nonneg (α := ℝ) n)
  have he : (n-1:ℝ) * ((j:ℝ)/(n-1)) = j := by field_simp
  linarith only [hb,hc,he,congrArg (p * ·) he,price_nn hp,exp_pos (-((j:ℝ)/(n-1)))]

end
end UE

