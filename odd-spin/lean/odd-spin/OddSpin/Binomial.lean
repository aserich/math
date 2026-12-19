module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter Topology
namespace OddSpin.Binomial

noncomputable section

/-- Descending factorial. -/
def falling (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => falling q n * (q-n)

/-- Real generalized binomial coefficient. -/
def coef (q : ℝ) (n : ℕ) := falling q n / n.factorial

@[simp] theorem coef_zero (q : ℝ) : coef q 0 = 1 := by simp [coef,falling]

theorem coef_succ (q : ℝ) (n : ℕ) :
    coef q (n+1) = coef q n * ((q-n)/(n+1:ℝ)) := by
  simp only [coef,falling,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [div_mul_div_comm,mul_comm (n.factorial:ℝ)]

@[simp] theorem coef_one (q : ℝ) : coef q 1 = q := by simp [coef_succ]

theorem coef_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    |coef q n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coef_succ,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    have hh : |q-n| ≤ (n:ℝ)+1 := by
      have hn : (0:ℝ) ≤ n := by positivity
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (by positivity)).mpr hh)).trans ih

theorem signed_coef_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    0 ≤ (-1:ℝ)^n * coef q (n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [coef_succ q (n+1),pow_succ]
    have hn : (0:ℝ) ≤ n := by positivity
    have hh : 0 ≤ -( (q-((n+1:ℕ):ℝ))/(((n+1:ℕ):ℝ)+1)) := by
      apply neg_nonneg.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) (by positivity)
    linarith [mul_nonneg ih hh]

theorem complex_deriv (q : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun u : ℂ => u ^ (q:ℂ)) z =
      (falling q n:ℂ) * z ^ ((q:ℂ)-n) := by
  induction n generalizing z with
  | zero => simp [falling]
  | succ n ih =>
    have he : iteratedDeriv n (fun u : ℂ => u ^ (q:ℂ)) =ᶠ[𝓝 z]
        (fun u => (falling q n:ℂ) * u ^ ((q:ℂ)-n)) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with u hu using ih hu
    have h := (Complex.hasStrictDerivAt_cpow_const (c := (q:ℂ)-n) hz).hasDerivAt
    rw [iteratedDeriv_succ,he.deriv_eq,(h.const_mul _).deriv,falling]
    push_cast
    rw [sub_add_eq_sub_sub, mul_assoc]

/-- The non-integer binomial series on the entire real disk of interest. -/
theorem hasSum (q : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => coef q n * x^n) ((1+x)^q) := by
  have hd : DifferentiableOn ℂ (fun u : ℂ => u ^ (q:ℂ)) (Metric.ball 1 1) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine (Complex.hasStrictDerivAt_cpow_const ?_).hasDerivAt.differentiableAt
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Metric.mem_ball,dist_eq_norm] at hz
    have hh := (Complex.abs_re_le_norm (z-1)).trans_lt hz
    simp only [Complex.sub_re,Complex.one_re] at hh
    linarith [(abs_lt.mp hh).1]
  have h1 : (1:ℂ)+x ∈ Metric.ball 1 1 := by
    simpa [Metric.mem_ball,dist_eq_norm,Complex.norm_real,Real.norm_eq_abs] using hx
  have h2 : 0 ≤ (1+x) := by linarith [(abs_lt.mp hx).1]
  rw [← Complex.hasSum_ofReal, Complex.ofReal_cpow h2, Complex.ofReal_add, Complex.ofReal_one]
  refine (Complex.hasSum_taylorSeries_on_ball hd h1).congr_fun ?_
  intro n
  rw [complex_deriv _ _ Complex.one_mem_slitPlane,Complex.one_cpow]
  simp only [coef,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_pow,smul_eq_mul, add_sub_cancel_left]
  simp only [div_eq_mul_inv]
  ring

theorem signed_sum (q : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((-1:ℝ)^n * coef q (n+1)) * x^(n+1))
      (1-(1-x)^q) := by
  have ht := hasSum q (x := -x) (by rwa [abs_neg])
  have ht' : HasSum (fun n : ℕ => coef q (n+1) * (-x)^(n+1)) ((1-x)^q - 1) := by
    rw [hasSum_nat_add_iff (f := fun n => coef q n * (-x)^n) 1]
    simpa [sub_eq_add_neg] using ht
  rw [← neg_sub]
  refine ht'.neg.congr_fun ?_
  intro n
  rw [neg_pow x, pow_succ (-1:ℝ)]
  ring

end
end OddSpin.Binomial
