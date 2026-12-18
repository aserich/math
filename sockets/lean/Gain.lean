import Quantization
open MeasureTheory ProbabilityTheory Finset Filter Real Selection Sockets
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
variable [DecidableEq X]

theorem gain_close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, GainClose (finiteObs K n) (full K) ε := by
  obtain ⟨C,hC,h⟩ := phi_modulus (Fintype.card X) (half_pos he)
  have ht : Tendsto (fun n : ℕ => C * (n:ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0] with n hn hn'
  intro p
  let ρ := bins K n (mix K)
  let f := fun u => ridge u p
  have ha (c : Cell X n) :
      |ρ c * f (average K n c) - ∫ y in cell K n c, f (likelihood K y) ∂mix K| ≤ ε * ρ c := by
    let s := cell K n c
    have hg : ∀ᵐ y ∂(mix K).restrict s, ‖f (average K n c) - f (likelihood K y)‖ ≤ ε := by
      filter_upwards [ae_restrict_mem (cell_meas K n c),ae_restrict_of_ae (means_close K hn'),
        ae_restrict_of_ae (bounded K)] with y hy hm hb
      rw [show code n (likelihood K y) = c from hy] at hm
      rw [Real.norm_eq_abs,abs_sub_comm]
      refine (h _ (p.bounds hb) _ (p.bounds hm.1)).trans ?_
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_dist p hm.2) hC)).trans
        ((add_le_add le_rfl hn.le).trans_eq (add_halves ε))
    have hg' := norm_integral_le_of_norm_le_const hg
    rw [integral_sub (integrable_const _) (integrable_test K (ridge_v p)).integrableOn,
      setIntegral_const,smul_eq_mul,Real.norm_eq_abs,Measure.real_def,Measure.real_def,Measure.restrict_apply_univ] at hg'
    exact hg'
  change |(∑ c, ρ c * f (average K n c)) - full K f| ≤ _
  rw [split K n (ridge_v p),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun c _ => ha c)).trans_eq
    (by rw [← mul_sum,ρ.one,mul_one]))
end Codes.Channel
