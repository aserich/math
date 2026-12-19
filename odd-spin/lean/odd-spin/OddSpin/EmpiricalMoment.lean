module
public import OddSpin.Empirical
public import OddSpin.Drawing

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica


/-! # The empirical mixed moments -/

open scoped BigOperators
variable {N n : ℕ} [NeZero N]

def word (b : Labels n) (g k : Fin n → Fin N) (s : Picture N) : ℝ :=
  ∏ i, spinBit (s (g (b i)) (k i))

omit [NeZero N] in
@[simp] lemma abs_word (b : Labels n) (g k : Fin n → Fin N) (s : Picture N) :
    |word b g k s| = 1 := by
  simp [word,Finset.abs_prod]

lemma model_word (b : Labels n) (s : Picture N) :
    monomial b (empirical s) = 𝔼 g, 𝔼 k, word b g k s := by
  simp only [monomial,empirical_scalar]
  rw [← expect_pi (fun j i => (𝔼 k, spinBit (s i k)) ^ width b j)]
  refine Finset.expect_congr rfl fun g _ => ?_
  unfold word
  rw [expect_pi (fun i j => spinBit (s (g (b i)) j))]
  let f := fun i => (𝔼 k, spinBit (s (g i) k))
  simpa only [Finset.prod_const,width] using
    (Finset.prod_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ)
      (g:=b) (fun _ _ => Finset.mem_univ _) f)

lemma expect_int {I Ω : Type} [Fintype I] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : I → Ω → ℝ) :
    (∫ s, (𝔼 i, f i s) ∂μ) = 𝔼 i, (∫ s, f i s ∂μ) := by
  simp only [Fintype.expect_eq_sum_div_card,integral_div]
  rw [integral_finsetSum _ (fun i _ => Integrable.of_finite)]

theorem empirical_error (μ : Measure (Picture N)) [IsProbabilityMeasure μ] (b : Labels n)
    {z : ℝ} (hz : |z| ≤ 1)
    (h : ∀ g k : Fin n → Fin N, Function.Injective g → Function.Injective k →
      (∫ s, word b g k s ∂μ) = z) :
    |mixed b (panel μ) - z| ≤ 4 * (n:ℝ)^2 / N := by
  rw [mixed_panel]
  simp_rw [model_word]
  rw [expect_int (f:=fun g s => 𝔼 k, word b g k s) μ]
  simp_rw [expect_int μ (word b _)]
  suffices |(𝔼 g, 𝔼 k, ∫ s, word b g k s ∂μ) - z| ≤ 4 * (Fintype.card (Fin n):ℝ)^2 / N by simpa using this
  refine two_draws ?_ h
  intro g k
  have he := norm_integral_le_of_norm_le_const (μ:=μ) (f:=word b g k) (C:=1)
    (by filter_upwards with s; simp)
  rw [Real.norm_eq_abs] at he
  refine (abs_sub _ _).trans ((add_le_add he hz).trans ?_)
  norm_num


end
end OddSpin.Tree
