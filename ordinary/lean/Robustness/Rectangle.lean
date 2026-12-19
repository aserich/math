module
public import RowLP.Statement

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! A rectangular second moment argument. The only possible correlations
are along a row or a column, with a smaller bound than on the diagonal. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : ℕ} {n τ : ℝ}

abbrev Grid (l : ℕ) := Fin l × Fin l

def envelope (n τ : ℝ) (i j : Grid l) :=
  1 + (if i.1 = j.1 then n*τ else 0) +
      (if i.2 = j.2 then n*τ else 0) +
      (if i = j then n^2*τ else 0)

theorem sum_envelope (i : Grid l) (hn : 0 ≤ n) (hl : n ≤ 3*(l:ℝ))
    (ht : 0 ≤ τ) :
    (∑ j, envelope n τ i j) ≤ (l:ℝ)^2 * (1+15*τ) := by
  unfold envelope
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    Fintype.sum_prod_type (fun j : Grid l => if i.1 = j.1 then n*τ else 0),
    Fintype.sum_prod_type (fun j : Grid l => if i.2 = j.2 then n*τ else 0)]
  rw [sum_comm (f:=fun a _ : Fin l => if i.1 = a then n*τ else 0)]
  simp [Grid]
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ (l:ℝ)*τ by positivity)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hl 2) ht
  linarith only [h1,h2]

theorem rare_zero {Z : Ω → ℝ} (hm : Measurable Z) {m : ℝ} (hp : 0 < m)
    (hi : Integrable Z μ) (hs : Integrable (fun x => Z x ^ 2) μ)
    (one : m * (1-2*τ) ≤ ∫ x, Z x ∂μ)
    (two : (∫ x, Z x ^ 2 ∂μ) ≤ m^2 * (1+15*τ)) :
    μ.real {x | Z x = 0} ≤ 19*τ := by
  have int : Integrable (fun x => (Z x - m)^2) μ := by
    simp_rw [sub_sq,show ∀ x : ℝ, 2*x*m = 2*m*x by intros;ring]
    exact (hs.sub (hi.const_mul _)).add (integrable_const _)
  have h : μ.real {x | Z x = 0} * m^2 ≤ ∫ x, (Z x - m)^2 ∂μ := by
    calc
      _ = ∫ _ in {x | Z x = 0}, m^2 ∂μ := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ x in {x | Z x = 0}, (Z x - m)^2 ∂μ := by
        refine setIntegral_mono_on (integrable_const _).integrableOn int.integrableOn
          (measurableSet_eq_fun hm measurable_const) ?_
        intro x hx
        change Z x = 0 at hx
        simp [hx]
      _ ≤ _ := setIntegral_le_integral int (Eventually.of_forall fun _ => sq_nonneg _)
  simp_rw [sub_sq,show ∀ x : ℝ, 2*x*m = 2*m*x by intros;ring] at h
  have hsub : Integrable (fun x => Z x ^ 2 - 2*m*Z x) μ := hs.sub (hi.const_mul _)
  rw [integral_add hsub (integrable_const _),
      integral_sub hs (hi.const_mul _),integral_const_mul,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [h,two,mul_le_mul_of_nonneg_left one hp.le]


theorem rectangle (W : Grid l → Ω → ℝ)
    (hp : 0 < l) (hn : 0 ≤ n) (hl : n ≤ 3*(l:ℝ)) (ht : 0 ≤ τ)
    (hm : ∀ i, Measurable (W i)) (hi : ∀ i, Integrable (W i) μ)
    (hpw : ∀ i j, Integrable (fun x => W i x * W j x) μ)
    (one : ∀ i, 1-2*τ ≤ ∫ x, W i x ∂μ)
    (two : ∀ i j, (∫ x, W i x * W j x ∂μ) ≤ envelope n τ i j) :
    μ.real {x | ∑ i, W i x = 0} ≤ 19*τ := by
  let Z := fun x => ∑ i, W i x
  have sq : (fun x => Z x ^ 2) = fun x => ∑ i, ∑ j, W i x * W j x := by
    funext x
    simp only [Z, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  have hw (i) : Integrable (fun x => ∑ j, W i x * W j x) μ :=
    integrable_finsetSum _ (fun j _ => hpw i j)
  apply rare_zero (Z:=Z) (Finset.measurable_fun_sum _ fun i _ => hm i)
    (show 0 < (l:ℝ)^2 by positivity) (integrable_finsetSum _ fun i _ => hi i)
  · rw [sq]
    exact integrable_finsetSum _ fun i _ => hw i
  · unfold Z
    rw [integral_finsetSum _ fun i _ => hi i]
    simpa [Grid,pow_two, mul_sub] using sum_le_sum (s:=univ) (fun i _ => one i)
  · change (∫ x, (fun x => Z x ^ 2) x ∂μ) ≤ _
    rw [show (∫ x, Z x ^ 2 ∂μ) = ∫ x, ∑ i, ∑ j, W i x * W j x ∂μ by
      exact congrArg (fun f => ∫ x, f x ∂μ) sq,integral_finsetSum _ (fun i _ => hw i)]
    calc
      _ ≤ ∑ _ : Grid l, (l:ℝ)^2 * (1+15*τ) := by
        apply sum_le_sum
        intro i _
        rw [integral_finsetSum _ fun j _ => hpw i j]
        exact (sum_le_sum (fun j _ => two i j)).trans (sum_envelope i hn hl ht)
      _ = _ := by simp [Grid];ring

end
end RowLP.Stability

