module

public import OddSpin.ChooseTilt
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OddSpin.OneStep
noncomputable section

/-!
# The limiting one-step law

We take variance v directly in gaussianReal. Its variable x thus has
the law of √v Z. The three odd monomials are separated at 1/2, 1/3,
and 1/4 in the support of tanh x.
-/

def normal (v : ℝ) := gaussianReal 0 v.toNNReal
instance (v : ℝ) : IsProbabilityMeasure (normal v) := by unfold normal; infer_instance

lemma normal_full {v : ℝ} (hv : 0 < v) : (normal v).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 (Real.toNNReal_pos.mpr hv).ne').isOpenPosMeasure

def tiltWeight (m x : ℝ) := (Real.cosh x)^m
def Z (m v : ℝ) := ∫ x, tiltWeight m x ∂normal v

def gaussianMoment (m v : ℝ) (j : ℕ) :=
  (∫ x, tiltWeight m x * (Real.tanh x)^(2*j) ∂normal v) / Z m v

def gaussianGram (m v : ℝ) : Mat := fun i j => gaussianMoment m v (i.val+j.val+1)

lemma tanh_cont : Continuous (Real.tanh : ℝ → ℝ) := by
  simp_rw [show (Real.tanh : ℝ → ℝ) = fun x => Real.sinh x / Real.cosh x by
    funext x; exact Real.tanh_eq_sinh_div_cosh x]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

lemma tiltWeight_pos (m x : ℝ) : 0 < tiltWeight m x := Real.rpow_pos_of_pos (Real.cosh_pos _) _

lemma tiltWeight_cont (m : ℝ) : Continuous (tiltWeight m) :=
  Real.continuous_cosh.rpow_const fun x => Or.inl (Real.cosh_pos x).ne'

lemma cosh_int (v : ℝ) : Integrable Real.cosh (normal v) := by
  have h := ((integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) 1).add
    (integrable_exp_mul_gaussianReal (-1))).div_const (2:ℝ)
  simpa only [normal,Pi.add_def,one_mul,neg_one_mul,show Real.cosh =
    fun x => (Real.exp x + Real.exp (-x))/2 by ext x; rw [Real.cosh_eq]] using h

lemma tiltWeight_int {m : ℝ} (hm : m ≤ 1) (v : ℝ) : Integrable (tiltWeight m) (normal v) := by
  apply (cosh_int v).mono' (tiltWeight_cont _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (tiltWeight_pos _ _)]
  simpa [tiltWeight] using Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) hm

lemma Z_pos {m v : ℝ} (hm : m ≤ 1) (hv : 0 < v) : 0 < Z m v := by
  have := normal_full hv
  exact integral_pos_of_integrable_nonneg_ne_zero (tiltWeight_cont _)
    (tiltWeight_int hm v) (fun x => (tiltWeight_pos _ x).le) (tiltWeight_pos _ 0).ne'

lemma moment_int {m : ℝ} (hm : m ≤ 1) (v : ℝ) (n : ℕ) :
    Integrable (fun x => tiltWeight m x * (Real.tanh x)^n) (normal v) := by
  apply (tiltWeight_int hm v).mono'
    (((tiltWeight_cont m).mul (tanh_cont.pow n)).aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (tiltWeight_pos _ _),abs_pow]
  exact mul_le_of_le_one_right (tiltWeight_pos _ _).le
    (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le)

lemma power_separates (w : Vec) (hw : w ≠ 0) :
    ∃ x, evaluate w (Real.tanh x) ≠ 0 := by
  by_contra! h
  have h' (q : ℝ) (hq : q ∈ Set.Ioo (-1:ℝ) 1) : evaluate w q = 0 := by
    simpa only [Real.tanh_artanh hq] using h (Real.artanh q)
  have h₁ := h' (1/2) (by constructor <;> norm_num)
  have h₂ := h' (1/3) (by constructor <;> norm_num)
  have h₃ := h' (1/4) (by constructor <;> norm_num)
  norm_num [evaluate, power, Fin.sum_univ_succ] at h₁ h₂ h₃
  apply hw
  funext i
  fin_cases i <;> norm_num <;> linarith

lemma gram_square (w : Vec) (x : ℝ) :
    evaluate w x ^ 2 = ∑ i, ∑ j, w i * w j * x^(2*(i.val+j.val+1)) := by
  rw [evaluate,sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2*(i.val+j.val+1) = (2*i.val+1)+(2*j.val+1) by omega,pow_add,power,power]
  ring

lemma form_sum (w : Vec) (A : Mat) : form A w = ∑ i, ∑ j, w i*w j * A i j := by
  simp only [form,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem gaussian_form_pos {m v : ℝ} (hm : m ≤ 1) (hv : 0 < v) (w : Vec) (hw : w ≠ 0) :
    0 < form (gaussianGram m v) w := by
  have := normal_full hv
  let F (i j : Fin 3) (x : ℝ) :=
    (w i * w j) * (tiltWeight m x * Real.tanh x^(2*(i.val+j.val+1)))
  have hi (i j) : Integrable (F i j) (normal v) := (moment_int hm v _).const_mul _
  have hj (i) : Integrable (fun x => ∑ j, F i j x) (normal v) :=
    integrable_finsetSum _ fun j _ => hi i j
  have hh (x) : tiltWeight m x * evaluate w (Real.tanh x)^2 = ∑ i, ∑ j, F i j x := by
    rw [gram_square,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold F; ring
  have hin : Integrable (fun x => tiltWeight m x * evaluate w (Real.tanh x)^2) (normal v) := by
    simp_rw [hh]
    exact integrable_finsetSum _ (fun i _ => hj i)
  have hc : Continuous (fun x => evaluate w (Real.tanh x)) := by
    unfold evaluate power
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (tanh_cont.pow _)
  obtain ⟨x,hx⟩ := power_separates w hw
  have hp : 0 < ∫ z, tiltWeight m z * evaluate w (Real.tanh z)^2 ∂normal v :=
    integral_pos_of_integrable_nonneg_ne_zero ((tiltWeight_cont _).mul (hc.pow 2)) hin
      (fun z => mul_nonneg (tiltWeight_pos _ _).le (sq_nonneg _))
      (mul_ne_zero (tiltWeight_pos m x).ne' (pow_ne_zero 2 hx))
  refine lt_of_lt_of_eq (div_pos hp (Z_pos hm hv)) ?_
  simp_rw [hh]
  rw [integral_finsetSum _ (fun i _ => hj i), form_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F gaussianGram gaussianMoment
  rw [integral_const_mul,mul_div_assoc]

end
end OddSpin.OneStep
