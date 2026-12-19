module
public import Fluctuations.Moments

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

variable {μ : Measure Paths} [IsProbabilityMeasure μ]

theorem odds_le (hk : 3 ≤ k) {j : ℕ} (hj : 0 < j) :
    signal k j + ((1+signal k j)⁻¹ - 1) ≤ 2*signal k j^2 := by
  let z := signal k j
  have ha : 1/2 ≤ 1+z := by unfold z; linarith [(abs_le.mp (signal_bound hk hj)).1]
  have hp : 0 < 1+z := by linarith
  change z + ((1+z)⁻¹-1) ≤ 2*z^2
  rw [show z + ((1+z)⁻¹-1) = z^2/(1+z) by field_simp; ring,div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg z)]

theorem inverse_part (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k) (L : ℕ) :
    Integrable (fun ω => (part d k h L ω)⁻¹) μ ∧
    (∫ ω, (part d k h L ω)⁻¹ ∂μ) ≤ norm2 d k h L ^ 2 := by
  let z (i : Fin L) := signal k (h+i.val+1)
  have he (ω : Paths) : (part d k h L ω)⁻¹ =
        exp (∑ i, z i * means d k h L i) *
        ∏ i : Fin L, ((1+z i)⁻¹) ^ takeFirst L ω i := by
    simp [part,likelihood,z,inv_pow,exp_neg,mul_comm]
  simp_rw [he]
  have ht := finite_mean hμ hd hk (fun i => (1+z i)⁻¹)
    (fun _ => (inv_pos.mpr (signal_pos hk (Nat.succ_pos _))).le) (∑ i, z i * means d k h L i)
  refine ⟨ht.1,ht.2.le.trans ?_⟩
  rw [norm2,sq,← exp_add,exp_le_exp,cost,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul,← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right (odds_le hk (Nat.succ_pos _)) (intensity_nn hd hk _)

theorem indicator_le (x w ε : ℝ) (hx : 0 < x) (hε : 0 < ε) (hw : w ≤ 0) :
    1 ≤ (x-w)^2 / ε^2 + ε*x⁻¹ := by
  rcases le_total x ε with h|h
  · exact le_add_of_nonneg_of_le (by positivity)
      (by rw [← div_eq_mul_inv,le_div_iff₀ hx,one_mul]; exact h)
  exact le_add_of_le_of_nonneg
    (by rw [le_div_iff₀ (by positivity),one_mul];exact pow_le_pow_left₀ hε.le (by linarith) 2)
    (by positivity)

theorem positive (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (hμ : HasCounts μ d (r+s) h) {W : Paths → ℝ} (hb : Moments μ d (r+s) h W) :
    ∀ᵐ ω ∂μ, 0 < W ω := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  let S := {ω | ¬0 < W ω}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const hb.measurable).compl
  let C := envelope d (r+s) h ^ 2
  suffices hh : ∀ ε : ℝ, 0 < ε → μ.real S ≤ ε * C by
    have hlim : Tendsto (fun ε : ℝ => ε*C) (𝓝[>] 0) (𝓝 (0*C)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at hlim
    exact le_antisymm (ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono hh)
      measureReal_nonneg
  intro ε hε
  have ht := (hb.quadratic.div_const (ε^2)).add_const (ε*C)
  rw [zero_div,zero_add] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun L => ?_
  have hi := inverse_part hμ P.hd2 P.hk L
  let f := part d (r+s) h L
  have hp (ω : Paths) : 0 < f ω := part_pos P.hk _ _ _ _
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq (mean_part hμ P.hd2 P.hk L).1.1).mpr
    (square_part hμ P.hd2 P.hk L).1
  have hj : Integrable (fun ω => (f ω - W ω)^2) μ :=
    (memLp_two_iff_integrable_sq (hf.sub hb.square).aestronglyMeasurable).mp (hf.sub hb.square)
  have hbound : (∫ ω, (f ω)⁻¹ ∂μ) ≤ C := hi.2.trans
    (pow_le_pow_left₀ (exp_pos _).le (ceiling P sub h _) 2)
  refine le_trans (b:=(∫ ω, (f ω - W ω)^2 ∂μ) / ε^2 + ε*(∫ ω, (f ω)⁻¹ ∂μ)) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound hε.le))
  rw [← integral_indicator_one hs,← integral_div,← integral_const_mul,
    ← integral_add (hj.div_const _) (hi.1.const_mul ε)]
  refine integral_mono ((integrable_const _).indicator hs)
    ((hj.div_const _).add (hi.1.const_mul ε)) fun ω => ?_
  by_cases hw : ω ∈ S
  · rw [Set.indicator_of_mem hw,Pi.one_apply]
    exact indicator_le _ _ _ (hp ω) hε (le_of_not_gt hw)
  rw [Set.indicator_of_notMem hw]
  have := hp ω
  exact add_nonneg (by positivity) (mul_nonneg hε.le (inv_pos.mpr this).le)

end
end Occupy.Product
