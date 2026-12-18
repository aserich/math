import Sockets.ChannelAnalysis
import OnePool.Statement

/-! Likelihood profiles for finite and measurable observations. -/
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
variable {X Y : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]

def mix := ((Fintype.card X : ℝ≥0∞)⁻¹) • (∑ x, K x)

theorem mix_unit : IsProbabilityMeasure (mix K) := by
  have hn : (Fintype.card X : ℝ≥0∞) ≠ 0 := by positivity
  constructor
  simp [mix,ENNReal.inv_mul_cancel hn]
attribute [local instance] mix_unit

omit [∀ x, IsProbabilityMeasure (K x)] in
theorem domination (x : X) (s : Set Y) :
    K x s ≤ (Fintype.card X : ℝ≥0∞) * mix K s := by
  have hn : (Fintype.card X : ℝ≥0∞) ≠ 0 := by positivity
  rw [mix,smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hn
    (by finiteness),one_mul,sum_apply]
  exact single_le_sum (f:=fun i => K i s) (fun _ _ => bot_le) (mem_univ x)

omit [∀ x, IsProbabilityMeasure (K x)] in
theorem ac (x : X) : K x ≪ mix K := by
  apply Measure.AbsolutelyContinuous.mk
  intro s _ h
  exact nonpos_iff_eq_zero.mp ((domination K x s).trans (by simp [h]))

def likelihood (y : Y) (x : X) := ((K x).rnDeriv (mix K) y).toReal

omit [Nonempty X] [∀ x, IsProbabilityMeasure (K x)] in
theorem measurable_likelihood : Measurable (likelihood K) :=
  Measurable.of_eval fun i => ((K i).measurable_rnDeriv (mix K)).ennreal_toReal

omit [Nonempty X] in
theorem int_lik (x : X) : Integrable (fun y => likelihood K y x) (mix K) :=
  integrable_toReal_of_lintegral_ne_top
    ((K x).measurable_rnDeriv _).aemeasurable
    (ne_of_lt (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top _ _)))

theorem mass (s : Set Y) (x : X) :
    ∫ y in s, likelihood K y x ∂mix K = (K x).real s :=
  Measure.setIntegral_toReal_rnDeriv (ac K x) s

theorem bounded :
    ∀ᵐ y ∂mix K, likelihood K y ∈ Selection.box X 0 (Fintype.card X) := by
  apply ae_all_iff.mpr
  intro i
  have ht : (fun y => likelihood K y i) ≤ᵐ[mix K] (fun _ => (Fintype.card X:ℝ)) := by
    refine ae_le_of_forall_setIntegral_le (int_lik K i) (integrable_const _) ?_
    intro s _ _
    rw [mass,setIntegral_const,smul_eq_mul,mul_comm]
    simpa [Measure.real_def,ENNReal.toReal_mul] using
      ENNReal.toReal_mono (by finiteness) (domination K i s)
  exact ht.mono fun _ hy => ⟨ENNReal.toReal_nonneg,hy⟩

abbrev Cell (X : Type) [Fintype X] (n : ℕ) := X → Fin (Fintype.card X * n + 1)

def code (n : ℕ) (u : X → ℝ) : Cell X n :=
  fun i => ⟨min ⌊u i*n⌋₊ (Fintype.card X*n),Nat.lt_succ_of_le (min_le_right _ _)⟩

omit [Nonempty X] in
theorem code_meas (n : ℕ) : Measurable (code (X:=X) n) := by
  apply Measurable.of_eval
  intro i
  let f := fun m : ℕ => (⟨min m (Fintype.card X*n),Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Fin (Fintype.card X*n+1))
  exact (measurable_of_countable f).comp (((show Measurable (fun u : X → ℝ => u i) from measurable_pi_apply i).mul_const (n:ℝ)).nat_floor)

omit [Nonempty X] in
theorem same_cell {n : ℕ} (hn : 0 < n) {u v : X → ℝ}
    (hu : u ∈ Selection.box X 0 (Fintype.card X))
    (hv : v ∈ Selection.box X 0 (Fintype.card X))
    (he : code n u = code n v) (i : X) : |u i - v i| ≤ (n:ℝ)⁻¹ := by
  have h (z : ℝ) (hz : z ≤ Fintype.card X) : ⌊z*n⌋₊ ≤ Fintype.card X*n :=
    Nat.floor_le_of_le (by push_cast;gcongr)
  have he' := congrArg Fin.val (congrFun he i)
  simp only [code,min_eq_left (h _ (hu i).2),min_eq_left (h _ (hv i).2)] at he'
  have h1 := Nat.floor_le (mul_nonneg (hu i).1 (Nat.cast_nonneg (α:=ℝ) n))
  have h2 := Nat.lt_floor_add_one (u i*n)
  rw [he'] at h1 h2
  rw [← one_div,le_div_iff₀ (by positivity),← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,abs_le]
  constructor <;> linarith [Nat.floor_le (mul_nonneg (hv i).1 (Nat.cast_nonneg (α:=ℝ) n)),
    Nat.lt_floor_add_one (v i*n)]
end Codes.Channel
