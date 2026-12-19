module

public import OddSpin.HjAffine

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

/-- Group the two signs at each axis. -/
def axisBias (b : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then (2+b^2)/rho b else if i = 1 then 2/rho b else 0
def axisTerm (b : ℝ) (d x : V3) (i : Fin 3) :=
  exp (axisBias b i - d i) * cosh (x i)
def terminal (b : ℝ) (d x : V3) :=
  log (∑ i, axisTerm b d x i) - priorLog b

lemma axis_pos (b : ℝ) (d x : V3) (i : Fin 3) :
    0 < axisTerm b d x i := mul_pos (exp_pos _) (cosh_pos _)

lemma axes_pos (b : ℝ) (d x : V3) :
    0 < ∑ i, axisTerm b d x i :=
  Finset.sum_pos (fun _ _ => axis_pos _ _ _ _) Finset.univ_nonempty

lemma cosh_change (a b c : ℝ) (hc : |a-b| ≤ c) :
    cosh a ≤ cosh b * exp c := by
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  rw [cosh_eq,cosh_eq,div_mul_eq_mul_div,add_mul,←exp_add,←exp_add]
  exact div_le_div_of_nonneg_right
    (add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith))) (by norm_num)

theorem calm_terminal (b : ℝ) (d : V3) : Calm (terminal b d) := by
  intro x y
  have he (i : Fin 3) : axisTerm b d x i ≤ axisTerm b d y i * exp ‖x-y‖ := by
    rw [axisTerm,axisTerm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cosh_change _ _ _ (norm_le_pi_norm (x-y) i))
      (exp_pos _).le
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  rw [← Finset.sum_mul] at ht
  have hw := log_le_log (axes_pos b d x) ht
  rw [log_mul (axes_pos _ _ _).ne' (exp_pos _).ne',log_exp] at hw
  unfold terminal
  linarith

theorem axis_lower (b : ℝ) (d x : V3) (i : Fin 3) :
    axisBias b i - d i - priorLog b + log (cosh (x i)) ≤ terminal b d x := by
  have ht := log_le_log (axis_pos b d x i) (Finset.single_le_sum (f:=axisTerm b d x)
      (fun j _ => (axis_pos _ _ _ j).le) (Finset.mem_univ _))
  conv_lhs at ht => rw [axisTerm,log_mul (exp_pos _).ne' (cosh_pos _).ne',log_exp]
  unfold terminal
  linarith

theorem pure_lower (b : ℝ) (d : V3) (i : Fin 3) (x : V3) :
    axisBias b i-d i-priorLog b-log 2+x i ≤ terminal b d x := by
  have hl : exp (x i)/2 ≤ cosh (x i) := by rw [cosh_eq];linarith [exp_pos (-x i)]
  have he := log_le_log (by positivity) hl
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at he
  linarith [axis_lower b d x i]

end
end OddSpin.HJ

