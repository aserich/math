module
public import OddSpin.MenuPower

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Signed Ising factor at a leaf

We separate the constant log cosh term before taking any iterated
logarithms. The remaining factors have mean one over an unbiased sign. -/
open Real
variable {k : ℕ}

def tiltSign (β : ℝ) (e : Bool) := if e then tanh β else -tanh β

lemma tiltSign_lt (β : ℝ) (e : Bool) : |tiltSign β e| < 1 := by
  cases e <;> simpa [tiltSign] using abs_tanh_lt_one β

lemma q_mean (z : ℝ) : (qLaw z).expect spin = tanh z := by
  change (∑ b : Bool, q z b * spin b) = _
  rw [Fintype.sum_bool,q_tanh,q_tanh]
  norm_num [spin]; ring

lemma q_means (v : Fin k → ℝ) :
    (FiniteLaw.pi (fun i => qLaw (v i))).expect (fun t => ∏ i, spin (t i)) =
    ∏ i, tanh (v i) := by
  rw [FiniteLaw.expect_pi_product (f:=fun _ => spin)]
  simp_rw [q_mean]

lemma boltzmann (β : ℝ) (e : Bool) (x : ℝ) (hx : |x|=1) :
    exp ((if e then β else -β)*x) = cosh β * (1 + tiltSign β e * x) := by
  have hc := (cosh_pos β).ne'
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hx with rfl|rfl <;>
    cases e <;> simp only [tiltSign,Bool.false_eq_true,ite_true,ite_false, mul_one, mul_neg,
      neg_neg, ←cosh_add_sinh,cosh_neg,sinh_neg,tanh_eq_sinh_div_cosh] <;> field_simp

lemma pay_exp (β : ℝ) (e s : Bool) (j : Fin (k+1)) (v : Fin k → ℝ) :
    exp (lastCost (signedTable k β e) j s v) =
      cosh β * (1 + tiltSign β e * spin s * ∏ i, tanh (v i)) := by
  rw [last_exp]
  have eh (t : Fin k → Bool) : exp (signedTable k β e (join j s t)) =
      cosh β * (1+tiltSign β e * spin s * ∏ i, spin (t i)) := by
    rw [Fusion.signed_join,boltzmann _ _ _ (by simp [abs_mul,Finset.abs_prod,OAI.DilutedSpinGlass.abs_spin]),mul_assoc]
  simp only [eh,FiniteLaw.expect_mul_left,FiniteLaw.expect_add,FiniteLaw.expect_const,q_means]

lemma mean_log (β z : ℝ) (e : Bool) (j : Fin (k+1)) (v : Fin k → ℝ) :
    FiniteLaw.spinLog (signedTable k β e) (join j z v) =
      log (1 + tiltSign β e * (tanh z * ∏ i, tanh (v i))) + log (cosh β) := by
  have hin : (qLaw z).expect spin ∈ Set.Ioo (-1) 1 := by
    rw [q_mean]; exact abs_lt.mp (abs_tanh_lt_one _)
  have he := last_mean (qLaw z) id (signedTable k β e) j v hin
  simp only [id_eq,q_mean,artanh_tanh] at he
  rw [←he,FiniteLaw.logMean,FiniteLaw.expMoment]
  simp only [one_mul,div_one,pay_exp,FiniteLaw.expect_mul_left,FiniteLaw.expect_add,
    FiniteLaw.expect_const,FiniteLaw.expect_mul_right,q_mean]
  have h : |tiltSign β e * (tanh z * ∏ i, tanh (v i))| < 1 := by
    rw [abs_mul,abs_mul]
    have hu := mul_le_mul (abs_tanh_lt_one z).le (partner_mean v) (abs_nonneg _) zero_le_one
    simpa using (mul_le_mul_of_nonneg_left hu (abs_nonneg (tiltSign β e))).trans_lt
      (by simpa using tiltSign_lt β e : |tiltSign β e| * (1*1) < 1)
  rw [mul_assoc,log_mul (cosh_pos β).ne' (by linarith [(abs_lt.mp h).1]),add_comm]

lemma pair_score {t : ℝ} (ht : |t| < 1) (x y : Layer.Spin [1]) :
    score (Layer.joint x y) (Layer.increment spinCoupling t) = log (1+t*(pol x*pol y)) := by
  have hn (z : Bool × Bool) : 0 < 1+t*spinCoupling z := by
    have hp := (abs_lt.mp (show |t*spinCoupling z| < 1 by
      rw [abs_mul]; nlinarith [spinBound z, abs_nonneg t])).1
    linarith
  simp only [Layer.joint,Layer.link,score,kids_node,free,one_ne_zero,ite_false,Layer.norm,
    Law.raw_avg,Layer.increment,atom_leaf,one_mul,Real.exp_log (hn _),div_one,
    Law.add,Law.const,Law.scale,pol,mean]
  simp only [spinCoupling,←mul_assoc,Law.scale]
  simp only [Law.avg,Finset.sum_mul,mul_assoc]


end
end OddSpin.Link
