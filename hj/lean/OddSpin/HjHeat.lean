module

public import OddSpin.HjPrior

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

abbrev lawV (v : ℝ≥0) := gaussianReal 0 v
def heat (v : ℝ≥0) (h : ℝ) := ∫ x, log (cosh (h+x)) ∂lawV v

lemma integrable_exp_abs (v : ℝ≥0) (a : ℝ) :
    Integrable (fun x => exp (a*|x|)) (lawV v) := by
  apply ((integrable_exp_mul_gaussianReal (μ:=0) (v:=v) a).add
      (integrable_exp_mul_gaussianReal (μ:=0) (v:=v) (-a))).mono' (by fun_prop)
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _),Pi.add_apply,neg_mul]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos hx,mul_neg]; exact le_add_of_nonneg_left (exp_pos _).le

lemma id_int (v : ℝ≥0) : Integrable (fun x => x) (lawV v) := by
  apply (integrable_exp_abs v 1).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,one_mul];linarith [add_one_le_exp |x|]

lemma heat_int (v : ℝ≥0) (h : ℝ) :
    Integrable (fun x => log (cosh (h+x))) (lawV v) := by
  apply ((integrable_const |h|).add (id_int v).abs).mono'
    (by
      have hh : Continuous (fun x : ℝ => cosh (h+x)) := by fun_prop
      exact hh.measurable.log.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (one_le_cosh _)),Pi.add_apply]
  refine le_trans ?_ (abs_add_le h x)
  rw [Real.log_le_iff_le_exp (cosh_pos _),Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self (h+x)),Real.exp_le_exp.mpr (neg_le_abs (h+x))]

lemma added_law (v u : ℝ≥0) :
    HasLaw (fun p : ℝ × ℝ => p.1 + p.2) (lawV (v+u))
      ((lawV v).prod (lawV u)) := by
  refine ⟨by fun_prop,?_⟩
  have he := gaussianReal_conv_gaussianReal (m₁:=0) (m₂:=0) (v₁:=v) (v₂:=u)
  rw [zero_add] at he
  exact he

theorem heat_step (v u : ℝ≥0) (h : ℝ) :
    Integrable (fun x => heat u (h+x)) (lawV v) ∧
    ∫ x, heat u (h+x) ∂lawV v = heat (v+u) h := by
  have hi := (added_law v u).integrable_comp (heat_int (v+u) h)
  have he := (added_law v u).integral_comp (heat_int (v+u) h).aestronglyMeasurable
  rw [integral_prod _ hi] at he
  simpa only [Function.comp_def,heat,add_assoc] using And.intro hi.integral_prod_left he

lemma heat_zero (x : ℝ) : heat 0 x = log (cosh x) := by
  simp only [heat,lawV,gaussianReal_zero_var]
  rw [integral_dirac]; simp

lemma heat_g (v : ℝ≥0) : heat v 0 = (v:ℝ)/2-g ((v:ℝ)/2) := by
  have hl : HasLaw (fun x => √v * x) (lawV v) normal := by
    refine ⟨by fun_prop,?_⟩
    unfold lawV normal
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    simp
  rw [heat,←hl.integral_comp (heat_int v 0).aestronglyMeasurable]
  simp [g,field,show 2*((v:ℝ)/2)= ↑v by ring]

end
end OddSpin.HJ

