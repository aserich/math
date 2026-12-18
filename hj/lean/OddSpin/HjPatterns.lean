module

public import OddSpin.HjGaussianBlock
public import Mathlib.Tactic.FinCases

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

abbrev Pattern (N : ℕ) := Fin N → Fin 5
def leftFlag (a : Fin 5) : ℝ := if a = 1 ∨ a = 2 then 1 else 0
def rightFlag (a : Fin 5) : ℝ := if a = 3 ∨ a = 4 then 1 else 0
def blank (a : Fin 5) : ℕ := if a = 0 then 1 else 0
def weight (b : ℝ) (a : Fin 5) := exp (-((rate b)^2 / rho b)*(leftFlag a+rightFlag a))
variable {N : ℕ} {b : ℝ}

def nFree (a : Pattern N) := ∑ i, blank (a i)
def xOf (b : ℝ) (a : Pattern N) := (∑ i, leftFlag (a i))/(N*rho b)
def vOf (b : ℝ) (a : Pattern N) := (∑ i, rightFlag (a i))/(N*rho b)
def W (b : ℝ) (a : Pattern N) := ∏ i, weight b (a i)
def logPattern (b : ℝ) (a : Pattern N) (z : Noise (nFree a)) :=
  logWeight N b (xOf b a) (vOf b a) z

theorem x_nonneg (hb : Small b) (a : Pattern N) : 0 ≤ xOf b a := by
  apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg _) hb.rho_pos.le)
  exact Finset.sum_nonneg (by intro i _;unfold leftFlag;split <;> simp)

theorem v_nonneg (hb : Small b) (a : Pattern N) : 0 ≤ vOf b a := by
  apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg _) hb.rho_pos.le)
  exact Finset.sum_nonneg (by intro i _;unfold rightFlag;split <;> simp)

theorem flag_sum (a : Fin 5) : (blank a : ℝ)+leftFlag a+rightFlag a = 1 := by
  fin_cases a <;> norm_num [blank,leftFlag,rightFlag]

theorem relation (hb : Small b) (hN : 0 < N) (a : Pattern N) :
    (nFree a:ℝ) = N*(1-occupied b (xOf b a) (vOf b a)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hr := hb.rho_pos
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => flag_sum (a i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  unfold nFree occupied xOf vOf
  rw [Nat.cast_sum,←add_div]
  rw [show (N:ℝ)*(1 - rho b*(((∑ i,leftFlag (a i))+(∑ i,rightFlag (a i)))/(N*rho b))) =
    N - (∑ i,leftFlag (a i))-(∑ i,rightFlag (a i)) by field_simp;ring]
  linarith

theorem w_formula (hb : Small b) (hN : 0 < N) (a : Pattern N) :
    W b a = exp (-(N*rate b*rate b*(xOf b a+vOf b a))) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hr := hb.rho_pos
  unfold W weight xOf vOf
  rw [← exp_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  field_simp

theorem atom_cost (hb : Small b) :
    exp (-(rate b ^ 2 / rho b)) ≤ rate b ^ 2 := by
  have hp := hb.pos
  have he : rate b ^ 2 / rho b = (rate b ^ 2)⁻¹ := by
    unfold rate rho;field_simp
  rw [he,exp_neg]
  have hr : 0 < rate b ^ 2 := sq_pos_of_pos hb.rate_pos
  exact (inv_le_comm₀ (exp_pos _) hr).mpr (by linarith [add_one_le_exp ((rate b^2)⁻¹)])

theorem total_cost (hb : Small b) (N : ℕ) :
    (∑ a : Pattern N, W b a) ≤ exp (N*(4*rate b^2)) := by
  have he : ∑ i, weight b i = 1+4*exp (-(rate b^2 /rho b)) := by
    norm_num [Fin.sum_univ_succ,weight,leftFlag,rightFlag]
    ring
  unfold W
  rw [←Fintype.prod_sum (fun _ : Fin N => weight b),Finset.prod_const, Finset.card_univ,
    Fintype.card_fin,he,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith [atom_cost hb,add_one_le_exp (4*rate b ^ 2)]

theorem block_moment (hb : Small b) (hN : 0 < N) (a : Pattern N) :
    (∫ z, exp (logPattern b a z * rate b) ∂law (nFree a)) ≤
      exp (N*rate b*(1+2800*rate b)) * W b a := by
  rw [w_formula hb hN,← exp_add]
  refine (pattern_estimate hb (x_nonneg hb a) (v_nonneg hb a) (relation hb hN a)).trans_eq ?_
  congr 1;ring

theorem moment_budget (hb : Small b) (hN : 0 < N) :
    (∑ a : Pattern N, ∫ z, exp (logPattern b a z * rate b) ∂law (nFree a)) ≤
      exp (N*rate b*(1+b^2/256)) := by
  refine (Finset.sum_le_sum (fun a _ => block_moment hb hN a)).trans ?_
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (total_cost hb N) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (margin hb)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hb.rate_pos.le)]

theorem zero_log (b : ℝ) (z : Noise (nFree (fun _ : Fin N => (0 : Fin 5)))) :
    logPattern b (fun _ : Fin N => 0) z = 0 := by
  simp [logPattern,logWeight,xOf,vOf,field,leftFlag,rightFlag,score,variancePart,occupied]

end
end OddSpin.HJ

