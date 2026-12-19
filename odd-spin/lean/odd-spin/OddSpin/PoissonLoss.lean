module

public import OddSpin.StarGap
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OddSpin.OneStep
noncomputable section

/-! Poisson averaging and the actual diagonal one-step functional. -/

lemma poisson_first (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff, ← summable_nat_add_iff 1]
  apply ((hasSum_one_poissonMeasure r).summable.mul_right (r:ℝ)).congr
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Nat.factorial_succ, pow_succ]
  push_cast
  have hn : (0:ℝ) < n+1 := by positivity
  field_simp

lemma large_poisson {r : ℝ≥0} (hr : 6 ≤ (r:ℝ)) :
    1/2 ≤ (poissonMeasure r).real {n | 2 ≤ n} := by
  have h : {n : ℕ | 2 ≤ n} = (({0} : Set ℕ) ∪ {1})ᶜ := by
    ext n; simp; omega
  rw [h,probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
    measureReal_union (by simp) (measurableSet_singleton _),
    poissonMeasure_real_singleton,poissonMeasure_real_singleton]
  norm_num
  have he : 2*(1+(r:ℝ)) ≤ Real.exp r := by
    have hl := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((r:ℝ)/2)) 2
    rw [Real.exp_half,Real.sq_sqrt (Real.exp_pos _).le] at hl
    nlinarith
  rw [Real.exp_neg]
  have hu := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.exp_pos r).le)
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hu
  linarith

def rate (p : ℕ) (b a : ℝ) : ℝ≥0 := ((p:ℝ)*(b^2/a^2)).toNNReal

lemma rate_high {p : ℕ} {b a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hab : a ≤ b/3) :
    6 ≤ (rate p b a : ℝ) := by
  rw [rate, Real.coe_toNNReal _ (by positivity)]
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hp')
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ ha.le hab 2]

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)
variable {p : ℕ} {b a m u η κ : ℝ}

lemma degree_int (h : Small a m) (r : ℝ≥0) :
    Integrable (atDegree X t a m) (poissonMeasure r) := by
  apply ((poisson_first r).mul_const (Real.log 2)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun n => (Real.norm_eq_abs _).trans_le (degree_bounds X t h n)

def site (a m : ℝ) (r : ℝ≥0) :=
  ∫ k, atDegree X t a m k ∂poissonMeasure r

/-- One-step diagonal value in the sign convention of the paper. The edge
integral here is a log, hence minus the edge cost. -/
def J (p : ℕ) (b a m : ℝ) :=
  (site (group X (p-1)) (grouped t (p-1)) a m (rate p b a) -
    b^2/a^2 * ((p:ℝ)-1) * edge (group X p) (grouped t p) a m)/m

def siteConstant (p : ℕ) (η u : ℝ) :=
  1/2 * (η^(2*(p-1)) * (lead p η u ^ 2 / 128))

def edgeConstant (p : ℕ) (b η : ℝ) :=
  32*b^2*((p:ℝ)-1)/η

lemma siteConstant_pos (p : ℕ) (hη : 0 < η) (hu : 0 < u) :
    0 < siteConstant p η u := by
  have := lead_pos hη hu p
  unfold siteConstant
  positivity

lemma pair_square (ha : 0 < a) (p : ℕ) (η u : ℝ) :
    sizePair p η u a ^ 2 / 32 =
      lead p η u ^ 2 / 128 * a^((12:ℝ)-8/p) := by
  rw [sizePair,mul_pow,← Real.rpow_mul_natCast ha.le]
  push_cast
  rw [show ((6:ℝ)-4/p)*2 = 12-8/p by ring]
  ring

theorem site_loss (hp : 1 ≤ p) (h : Small a m) (hab : a ≤ b/3) (hu : 0 < u) (hu' : u ≤ 1)
    (hη : 0 < η) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (hsmall : 2*1546 * a^((2:ℝ)/p) ≤ lead p η u)
    (ht : Targeted X t κ (target p m u a))
    (hgood : η ≤ X.outer.real (good X κ)) :
    siteConstant p η u * a^((12:ℝ)-8/p) ≤
      site (group X (p-1)) 0 a m (rate p b a) -
      site (group X (p-1)) (grouped t (p-1)) a m (rate p b a) := by
  let Y := group X (p-1)
  let z := grouped t (p-1)
  let r := rate p b a
  have hi := (degree_int Y 0 h r).sub (degree_int Y z h r)
  have hs : ∀ k ∈ {n : ℕ | 2 ≤ n},
      η^(2*(p-1)) * (sizePair p η u a ^ 2 / 32) ≤
      (atDegree Y 0 a m - atDegree Y z a m) k := by
    intro k hk
    change 2 ≤ k at hk
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    exact degree_gain X t hp h hu hu' hη hm hm' hsmall ht hgood n
  have hh := Twist.good_integral hi (fun n => sub_nonneg.mpr (degree_le Y z h n))
    (Set.to_countable _).measurableSet (large_poisson (rate_high hp h.pos hab)) (by positivity) hs
  simp only [Pi.sub_apply] at hh
  rw [pair_square h.pos,integral_sub (degree_int Y 0 h r) (degree_int Y z h r)] at hh
  unfold site siteConstant
  exact le_trans (le_of_eq (by ring)) hh

end
end OddSpin.OneStep
