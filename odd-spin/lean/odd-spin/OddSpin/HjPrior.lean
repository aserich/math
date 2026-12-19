module

public import OddSpin.HjSix

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {N : ℕ} {b : ℝ}

def siteBias (b : ℝ) (i : Fin 6) : ℝ :=
  (2+b^2)/rho b*leftFlag (strip i)+2/rho b*rightFlag (strip i)-log 2

def prior (b : ℝ) (i : Fin 6) : ℝ := exp (siteBias b i - priorLog b)

theorem prior_normalized (b : ℝ) : ∑ i, prior b i = 1 := by
  unfold prior siteBias
  simp only [exp_sub, ←Finset.sum_div]
  rw [div_eq_one_iff_eq (exp_pos _).ne']
  unfold priorLog
  conv_rhs => rw [exp_log (by positivity)]
  norm_num [Fin.sum_univ_succ,strip,leftFlag,rightFlag,exp_log (show (0:ℝ)<2 by norm_num)]
  ring

theorem prior_identity (hb : Small b) (hN : 0 < N) (s : Spins N) :
    ∏ i, prior b (read s i) = exp (logPrior b s-N*priorLog b) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hr := hb.rho_pos
  unfold prior siteBias logPrior
  rw [←exp_sum]
  simp only [strip_read, Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,xOf,vOf]
  congr 1
  field_simp

end
end OddSpin.HJ

