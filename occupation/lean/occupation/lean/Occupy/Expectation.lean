module
public import Occupy.Batch
public import Occupy.Stirling

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

def tiltRate (d : ℕ) : ℝ := ((d:ℝ)-1)/d
def density (r s d : ℕ) : ℝ :=
  total r s / ((r:ℝ)+s) * (1-(d:ℝ)/critical r s)

/-- Explicit normalization, later identified with the first moment. -/
def firstZ (A : Batch r s d) :=
  ((A.a+A.b).choose A.a:ℝ) / ((d*A.a+d*A.b).choose (d*A.a):ℝ) * ((r+s).choose r:ℝ)^A.m

theorem firstZ_pos (A : Batch r s d) : 0 < firstZ A :=
  mul_pos (div_pos (comb_pos _ _) (comb_pos _ _)) (pow_pos (comb_pos _ _) _)

theorem Params.crit (P : Params r s d) : 2 < critical r s ∧ critical r s < (r:ℝ)+s :=
  critical_bounds P.hr P.hs P.hk

theorem Params.lt_k (P : Params r s d) (sub : (d:ℝ) < critical r s) : d < r+s := by
  exact_mod_cast sub.trans P.crit.2

theorem Params.tilt_pos (P : Params r s d) : 0 < tiltRate d := by
  have hd : (1:ℝ) < d := by exact_mod_cast P.hd2
  exact div_pos (sub_pos.mpr hd) (by linarith)

theorem Params.gap (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    tiltRate d < frac r s := by
  have hd := P.hd
  have hu := (rate P.hr P.hs P.hk).2.1
  rw [critical,lt_div_iff₀ (sub_pos.mpr hu)] at sub
  rw [tiltRate,div_lt_iff₀ (by positivity)]
  linarith

theorem Params.density_neg (P : Params r s d) (sup : critical r s < d) :
    density r s d < 0 := by
  have hr := P.hr
  have hs := P.hs
  have ht := total_pos (show (0:ℝ) < r by positivity) (show (0:ℝ) < s by positivity)
  have hc : 0 < critical r s := lt_trans (by norm_num) P.crit.1
  exact mul_neg_of_pos_of_neg (div_pos ht (by positivity)) (sub_neg.mpr ((one_lt_div hc).mpr sup))

theorem density_mul (P : Params r s d) (A : Batch r s d) :
    A.n * density r s d =
      -((d:ℝ)-1)*total A.a A.b + A.m * log ((r+s).choose r) := by
  have hd := P.hd
  have hr := P.hr
  have hs := P.hs
  have hn : (0:ℝ)<r+s := by positivity
  have he := (rate hr hs P.hk).2.2
  rw [density,critical,one_div,div_inv_eq_mul,he]
  have e1 : (A.n:ℝ)*(total r s/(r+s:ℝ))= total A.a A.b := by
    apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 by positivity)
    rw [← mul_assoc,A.size,A.bal_total,mul_assoc,mul_div_cancel₀ _ hn.ne']
  rw [← mul_assoc,e1]
  linear_combination (frac r s) * A.bal_total

theorem firstZ_formula (P : Params r s d) (A : Batch r s d) :
    firstZ A = front d A.a A.b * exp (A.n * density r s d) := by
  rw [firstZ,front_rule,density_mul P,exp_add,exp_nat_mul,exp_log (comb_pos r s),mul_assoc]

theorem front_batch (P : Params r s d) :
    Tendsto (fun A => front d A.a A.b) (large r s d) (𝓝 √(d:ℝ)) :=
  front_limit P.hd (many_a P.hr P.hd) (many_b P.hs P.hd)

theorem log_firstZ (P : Params r s d) :
    Tendsto (fun A => log (firstZ A)/A.n) (large r s d) (𝓝 (density r s d)) := by
  have hd := P.hd
  have h := ((front_batch P).log (by positivity)).div_atTop (many_nR P.hr hd (s:=s))
  have g := h.add_const (density r s d)
  rw [zero_add] at g
  apply g.congr
  intro A
  have hn := A.npos P.hr
  rw [firstZ_formula P,log_mul (front_pos _ _ _).ne' (exp_pos _).ne',log_exp,
    add_div,mul_div_cancel_left₀ _ (by positivity)]

theorem firstZ_vanish (P : Params r s d) (sup : critical r s < d) :
    Tendsto firstZ (large r s d) (𝓝 0) := by
  have g := (many_nR P.hr P.hd (s:=s)).atTop_mul_const_of_neg (P.density_neg sup)
  have h := (front_batch P).mul (Real.tendsto_exp_atBot.comp g)
  rw [mul_zero] at h
  exact h.congr (fun A => (firstZ_formula P A).symm)
end
end Occupy
