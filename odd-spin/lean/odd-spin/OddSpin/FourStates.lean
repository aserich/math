module

public import OddSpin.Counts

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open OddSpin.Join

namespace OddSpin.Cross
noncomputable section

/-- The probability generating function at any nonnegative real argument. -/
theorem pgf (r : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) :
    Integrable (fun n : ℕ => x^n) (poissonMeasure r) ∧
    (∫ n : ℕ, x^n ∂poissonMeasure r) = Real.exp (r*(x-1)) := by
  let f := fun n : ℕ => Real.exp (-(r:ℝ)) * (r:ℝ)^n / (n.factorial:ℝ) * x^n
  have hh := (hasSum_one_poissonMeasure (r * x.toNNReal)).mul_left (Real.exp (r*(x-1)))
  rw [mul_one] at hh
  have h : HasSum f (Real.exp (r*(x-1))) := by
    refine hh.congr_fun ?_
    intro n
    simp only [f,NNReal.coe_mul,Real.coe_toNNReal _ hx, mul_pow]
    rw [← mul_div_assoc,← mul_assoc,← Real.exp_add,show (r:ℝ)*(x-1) + -(r*x) = -r by ring]
    ring
  have hi : Integrable (fun n : ℕ => x^n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx _)] using h.summable
  exact ⟨hi,(hasSum_integral_poissonMeasure hi).unique h⟩

abbrev Sample := Counts × Counts

/-- Each axis has equal rates for the independent positive and negative signs. -/
def joint (a b : ℝ≥0) := (law (a,a)).prod (law (b,b))
instance (a b : ℝ≥0) : IsProbabilityMeasure (joint a b) := by unfold joint; infer_instance

def power (x y : ℝ) (m : Counts) : ℝ := x^m.1 * y^m.2

theorem power_int (r : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Integrable (power x y) (law (r,r)) :=
  (pgf r x hx).1.mul_prod (pgf r y hy).1

theorem power_mean (r : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ m, power x y m ∂law (r,r)) = Real.exp ((r:ℝ) * (x+y-2)) := by
  unfold power law
  rw [integral_prod_mul (fun n : ℕ => x^n) (fun n : ℕ => y^n),
    (pgf r x hx).2,(pgf r y hy).2,← Real.exp_add]
  congr 1;ring

def pair (x y : ℝ) (m : Counts) := power x y m + power y x m
def allFour (x y : ℝ) (w : Sample) := pair x y w.1 + pair x y w.2

theorem pair_int (r : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Integrable (pair x y) (law (r,r)) :=
  (power_int r hx hy).add (power_int r hy hx)

theorem pair_mean (r : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ m, pair x y m ∂law (r,r)) = 2*Real.exp ((r:ℝ) * (x+y-2)) := by
  unfold pair
  rw [integral_add (power_int r hx hy) (power_int r hy hx),
    power_mean _ hx hy,power_mean _ hy hx,add_comm y x,two_mul]

theorem four_int (a b : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Integrable (allFour x y) (joint a b) :=
  ((pair_int a hx hy).comp_fst _).add ((pair_int b hx hy).comp_snd _)

theorem four_mean (r : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ w, allFour x y w ∂joint r r) = 4*Real.exp ((r:ℝ) * (x+y-2)) := by
  unfold allFour joint
  rw [integral_add ((pair_int r hx hy).comp_fst _) ((pair_int r hx hy).comp_snd _),
    integral_fun_fst (pair x y),integral_fun_snd (pair x y),pair_mean _ hx hy]
  simp;ring

/-- Uniform reference measure on ±e₁ and ±e₂ at amplitude 4/5. -/
def part (w : Sample) := allFour (9/5) (1/5) w / 4

def value (a b : ℝ≥0) := ∫ w, Real.log (part w) ∂joint a b

theorem power_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : Counts) : 0 < power x y m :=
  mul_pos (pow_pos hx _) (pow_pos hy _)

theorem pair_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : Counts) : 0 < pair x y m :=
  add_pos (power_pos hx hy _) (power_pos hy hx _)

theorem part_pos (w : Sample) : 0 < part w := by
  exact div_pos (add_pos (pair_pos (by norm_num) (by norm_num) _)
    (pair_pos (by norm_num) (by norm_num) _)) (by norm_num)

theorem log_part_int (a b : ℝ≥0) : Integrable (fun w => Real.log (part w)) (joint a b) := by
  have ih : Integrable part (joint a b) :=
    (four_int a b (by norm_num : 0 ≤ (9:ℝ)/5) (by norm_num : 0 ≤ (1:ℝ)/5)).div_const _
  have ik : Integrable (fun w : Sample => 4 * power (5/9) 5 w.1) (joint a b) :=
    ((power_int a (by norm_num : 0 ≤ (5:ℝ)/9) (by norm_num : (0:ℝ) ≤ 5)).comp_fst _).const_mul _
  refine (ih.add ik).mono' Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs]
  have hw : 0 < power (9/5) (1/5) w.1 := power_pos (by norm_num) (by norm_num) _
  have hq : 0 < power (5/9) 5 w.1 := power_pos (by norm_num) (by norm_num) _
  have hb : (part w)⁻¹ ≤ 4 * power (5/9) 5 w.1 := by
    have hl : power (9/5) (1/5) w.1 / 4 ≤ part w := by
      unfold part allFour
      have h := pair_pos (show (0:ℝ) < 9/5 by norm_num) (show (0:ℝ) < 1/5 by norm_num) w.2
      have h' := power_pos (show (0:ℝ) < 1/5 by norm_num) (show (0:ℝ) < 9/5 by norm_num) w.1
      unfold pair at *
      linarith
    refine (one_div_le_one_div_of_le (by positivity) hl |>.trans_eq ?_) |>.trans' (one_div _).symm.le
    rw [one_div, inv_div,div_eq_mul_inv]
    simp only [power, mul_inv, ← inv_pow]
    norm_num
  have h := Real.log_le_sub_one_of_pos (part_pos w)
  have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr (part_pos w))
  rw [Real.log_inv] at h'
  change |Real.log _| ≤ part w + _
  rw [abs_le]
  constructor <;> linarith [part_pos w]

end
end OddSpin.Cross

