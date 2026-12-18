module
public import Bethe.TenTerms
public import Bethe.ExcessBoundary

@[expose] public section
namespace Bethe.Bimodal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Regular

def x : ℝ := 81/113
def info := x*log (3*x) + (1-x)*log (3*(1-x)/2)
def witness := (65:ℝ)/64*log (5547/5537) + info/64

theorem allowed : Allowed 2 x := by norm_num [Allowed,floorProb,x]

theorem cost : site 2 0 x - log 3 = -info := by
  have hx : 0 < x := by norm_num [x]
  have hr : 0 < 1-x := by norm_num [x]
  rw [site,h,info,log_div (by positivity) (by norm_num),
    log_mul (by norm_num) hr.ne',log_mul (by norm_num) hx.ne']
  unfold negMulLog
  ring

theorem certified : (661:ℝ)/100000 < witness := by
  have hm : 3*x = 243/113 := by norm_num [x]
  have hn : 3*(1-x)/2 = 48/113 := by norm_num [x]
  rw [witness,info,hm,hn,x]
  linarith only [first_estimate,second_estimate,third_estimate]

theorem ratio : rho 4 (log (3/2)) = 27/8 ∧ exp (4*log (3/2)) = 81/16 := by
  have he (n : ℕ) : exp (n*log (3/2)) = (3/2:ℝ)^n := by
    rw [← log_pow,exp_log (by positivity)]
  constructor
  · norm_num [rho,show (4:ℝ)-1=3 by norm_num,show exp (3*log (3/2)) = (3/2:ℝ)^3 by
      simpa only [Nat.cast_ofNat] using he 3]
  norm_num at *
  norm_num [show exp (4*log (3/2)) = (3/2:ℝ)^4 by simpa only [Nat.cast_ofNat] using he 4]

theorem degree_four :
    defect 4 2 (43/30) (log (3/2)) = 0 ∧ spin 2 (4*log (3/2)) = x := by
  norm_num [defect,spin,ratio.1,ratio.2,x,exp_log (by norm_num : (0:ℝ)<3/2)]

theorem scalar_log (v : ℝ) :
    phi 4 2 (43/30) v =
    log (A 2 (43/30) (rho 4 v)^2/Q 4 2 v^3) := by
  have ha := A_pos (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)≤43/30) (rho_pos 4 v)
  have he := Q_pos (by norm_num : (0:ℝ)<2) 4 v
  rw [phi,log_div (by positivity) (by positivity),log_pow,log_pow]
  push_cast;ring

theorem scalar_gain : phi 4 2 (43/30) (log (3/2)) - phi 4 2 (43/30) 0 = log (5547/5537) := by
  rw [scalar_log,scalar_log,rho_zero,ratio.1,Q,Q,ratio.2]
  rw [← log_div (by norm_num [A]) (by norm_num [A])]
  congr 1;norm_num [A]

theorem link_gain :
    2*Excess.bond 2 (43/30) x x = log (5547/5537) + info := by
  have he := phi_fixed (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 43/30) degree_four.1
  have hz := scalar_gain
  rw [disordered 4 (by norm_num) (by norm_num)] at hz
  rw [degree_four.2,score] at he
  rw [Excess.bond,Tree.baseBond,log_div (by norm_num) (by norm_num)]
  norm_num only [show (1:ℝ)+2=3 by norm_num] at *
  linarith only [he,hz,cost]

theorem linear_comparison :
    (40:ℝ)/13*theta 2 (43/30) = 1720/1729 ∧ (1720:ℝ)/1729 < 1 ∧
    (40:ℝ)/13*theta 2 (13/9) = 1 ∧ (43:ℝ)/30 < 13/9 := by norm_num [theta]

end
end Bethe.Bimodal
