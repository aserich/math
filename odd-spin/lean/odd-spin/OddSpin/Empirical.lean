module
public import OddSpin.RandomLaw
public import OddSpin.PartitionLaw
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica


/-! # Empirical law of child magnetizations -/

open scoped BigOperators
variable {N n : ℕ} [NeZero N]

def ballot (N : ℕ) := (N:ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))

instance : IsProbabilityMeasure (ballot N) where
  measure_univ := by
    simp only [ballot,smul_apply,smul_eq_mul,Measure.count_apply_finite,
      Set.toFinite]
    simp [ENNReal.inv_mul_cancel,Nat.cast_ne_zero.mpr (NeZero.ne N)]

omit [NeZero N] in
lemma ballot_expect (f : Fin N → ℝ) :
    (∫ x, f x ∂ballot N) = 𝔼 i, f i := by
  simp [ballot,integral_smul_measure,integral_count,Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]

abbrev Picture (N : ℕ) := Fin N → Fin N → Bool

def spinBit (s : Bool) : ℝ := if s then 1 else -1
@[simp] lemma abs_bit (s) : |spinBit s| = 1 := by cases s <;> simp [spinBit]

def empiricalMag (s : Picture N) (i : Fin N) : Val :=
  ⟨𝔼 j, spinBit (s i j),abs_le.mp ((Finset.abs_expect_le _ _).trans (by simp))⟩

def empirical (s : Picture N) : Child :=
  ⟨(ballot N).map (empiricalMag s), ⟨by rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ]; simp⟩⟩

lemma empirical_scalar (s : Picture N) (j : ℕ) :
    scalar j (empirical s) = 𝔼 i, (𝔼 k, spinBit (s i k))^j := by
  change (∫ v, (v.val:ℝ)^j ∂(ballot N).map (empiricalMag s)) = _
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop),ballot_expect]
  rfl

abbrev Labels (n : ℕ) := Fin n → Fin n

def width (b : Labels n) (j : Fin n) := (Finset.univ.filter (fun i => b i = j)).card

def monomial (b : Labels n) (y : Child) := ∏ j, scalar (width b j) y

lemma monomial_cont (b : Labels n) : Continuous (monomial b) :=
  continuous_finsetProd _ fun _ _ => scalar_cont _

def mixed (b : Labels n) (z : Directing) := ∫ y, monomial b y ∂z.toMeasure

lemma mixed_cont (b : Labels n) : Continuous (mixed b) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨_, monomial_cont b⟩ : C(Child,ℝ))

def panel (μ : Measure (Picture N)) [IsProbabilityMeasure μ] : Directing :=
  ⟨μ.map empirical, ⟨by rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ]; simp⟩⟩

lemma mixed_panel (μ : Measure (Picture N)) [IsProbabilityMeasure μ] (b : Labels n) :
    mixed b (panel μ) = ∫ s, monomial b (empirical s) ∂μ :=
  integral_map (measurable_of_finite _).aemeasurable (monomial_cont b).aestronglyMeasurable


end
end OddSpin.Tree
