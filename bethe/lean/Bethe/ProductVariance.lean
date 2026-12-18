module
public import Bethe.ConditionalFields

@[expose] public section
namespace Bethe.CM.Average
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {I X : Type} [Fintype I] [MeasurableSpace X] (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (f : I → X → ℝ) {L : ℝ}
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ L)
    (hz : ∀ i, (∫ x, f i x ∂μ i) = 0)


omit [Fintype I] in
include hm hb in
theorem pair_int (i j : I) :
    Integrable (fun z : I → X => f i (z i) * f j (z j)) (Measure.infinitePi μ) :=
  int_bound (((hm i).comp (measurable_pi_apply i)).mul ((hm j).comp (measurable_pi_apply j)))
    (L:=L*L) fun z => by
      rw [abs_mul]
      exact mul_le_mul (hb i _) (hb j _) (abs_nonneg _) ((abs_nonneg _).trans (hb i (z i)))

omit [Fintype I] in
include hm hz in
theorem cross {i j : I} (h : i ≠ j) :
    (∫ z, f i (z i) * f j (z j) ∂Measure.infinitePi μ) = 0 := by
  have he : MeasurePreserving (fun z : I → X => (z i,z j))
      (Measure.infinitePi μ) ((μ i).prod (μ j)) :=
    ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),
      Measure.infinitePi_map_eval_prod h⟩
  exact (expectation he (g:=fun t => f i t.1 * f j t.2)
    (((hm i).comp measurable_fst).mul ((hm j).comp measurable_snd))).trans
      ((integral_prod_mul (f i) (f j)).trans (by rw [hz i,zero_mul]))

include hm hb hz in
theorem diagonal :
    (∫ z, (∑ i, f i (z i))^2 ∂Measure.infinitePi μ) ≤ Fintype.card I * L^2 := by
  have hi := pair_int μ f hm hb
  have he (z : I → X) : (∑ i, f i (z i))^2 = ∑ i, ∑ j, f i (z i) * f j (z j) := by
    rw [sq,sum_mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  calc
    _ ≤ ∑ _ : I, L^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hi i j),sum_eq_single_of_mem i (mem_univ _)
        (fun j _ hj => cross μ f hm hz hj.symm)]
      have hh := integral_mono (hi i i) (integrable_const (L^2)) (fun z => by
        dsimp
        rw [← sq,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb i _) 2)
      simpa only [integral_const,probReal_univ,one_smul] using hh
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

def centered (z : I → X) := (∑ i, f i (z i)) / (Fintype.card I:ℝ)

include hm hb hz in
theorem variance [Nonempty I] :
    (∫ z, (centered f z)^2 ∂Measure.infinitePi μ) ≤ L^2 / (Fintype.card I:ℝ) := by
  simp_rw [centered,div_pow]
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (diagonal μ f hm hb hz) (sq_nonneg _)).trans_eq ?_
  have hp : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp

include hm hb in
theorem centered_int : Integrable (centered f) (Measure.infinitePi μ) :=
  (integrable_finsetSum _ (fun i _ => int_bound ((hm i).comp (measurable_pi_apply i))
    (fun z => hb i (z i)))).div_const _

include hm hb in
theorem square_int : Integrable (fun z => (centered f z)^2) (Measure.infinitePi μ) := by
  simp_rw [centered,div_pow,sq,sum_mul_sum]
  exact (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    pair_int μ f hm hb i j))).div_const _

end
end Bethe.CM.Average
