import Gain
open MeasureTheory ProbabilityTheory Finset Filter Real Selection Sockets
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
variable [DecidableEq X]

theorem compare_test {b ε : ℝ} (hb : 1 ≤ b) {f : (X → ℝ) → ℝ} (hf : Continuous f)
    (he : 0 < ε) : ∀ᶠ n in atTop, ∀ L : Rate X, Chan L b →
    |(finiteObs K n ⋆ₛ L) f - (full K ⋆ₛ L) f| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_box X 0 (Fintype.card X*b)).uniformContinuousOn_of_continuous hf.continuousOn) ε he
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*b) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const b
  filter_upwards [ht.eventually (gt_mem_nhds hd),eventually_gt_atTop 0] with n hn hn'
  intro L l
  let g := fun u : X → ℝ => L fun v => f (u*v)
  have hg : Continuous g := l.vary (hf.comp (continuous_fst.mul continuous_snd))
  let ρ := bins K n (mix K)
  have ha (c : Cell X n) :
      |ρ c * g (average K n c) - ∫ y in cell K n c, g (likelihood K y) ∂mix K| ≤ ε * ρ c := by
    let s := cell K n c
    have hg' : ∀ᵐ y ∂(mix K).restrict s, ‖g (average K n c) - g (likelihood K y)‖ ≤ ε := by
      filter_upwards [ae_restrict_mem (cell_meas K n c),ae_restrict_of_ae (means_close K hn'),
        ae_restrict_of_ae (bounded K)] with y hy hm hx
      rw [show code n (likelihood K y) = c from hy] at hm
      have h1 (z : X → ℝ) : Continuous (fun w => f (z*w)) :=
        hf.comp (continuous_const.mul continuous_id)
      rw [Real.norm_eq_abs]
      unfold g
      rw [← l.sub (h1 _) (h1 _)]
      refine (Supports.bound l.supp l.toRules ((h1 _).sub (h1 _)) (c:=ε) ?_).trans_eq
        (by rw [l.unit,mul_one])
      intro v hv
      have mul {w : X → ℝ} (hw : w ∈ box X 0 (Fintype.card X)) :
          w*v ∈ box X 0 (Fintype.card X*b) := fun i =>
        ⟨mul_nonneg (hw i).1 (hv i).1,mul_le_mul (hw i).2 (hv i).2 (hv i).1 (by positivity)⟩
      simp only [Pi.sub_apply]
      rw [← Real.dist_eq,dist_comm]
      apply le_of_lt
      refine hδ _ (mul hx) _ (mul hm.1) (lt_of_le_of_lt ?_ hn)
      apply (dist_pi_le_iff (mul_nonneg (by positivity) (zero_le_one.trans hb))).mpr
      intro i
      rw [Real.dist_eq,Pi.mul_apply,Pi.mul_apply,← sub_mul,abs_mul,abs_of_nonneg (hv i).1]
      exact mul_le_mul (hm.2 i) (hv i).2 (hv i).1 (by positivity)
    have h' := norm_integral_le_of_norm_le_const hg'
    rw [integral_sub (integrable_const _) (integrable_test K hg).integrableOn,
      setIntegral_const,smul_eq_mul,Real.norm_eq_abs,Measure.real_def,Measure.real_def,
      Measure.restrict_apply_univ] at h'
    exact h'
  change |(∑ c, ρ c * g (average K n c)) - full K g| ≤ _
  rw [split K n hg,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun c _ => ha c)).trans_eq
    (by rw [← mul_sum,ρ.one,mul_one]))

theorem posterior_test {b ε : ℝ} (hb : 1 ≤ b) (p : Selection.Dist X)
    {f : Selection.Dist X → ℝ} (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ L : Rate X, Chan L b →
      |av (out p (finiteObs K n ⋆ₛ L)) f - av (out p (full K ⋆ₛ L)) f| ≤ ε := by
  filter_upwards [compare_test K hb (wt_ct p p hf) he] with n hn
  intro L l
  rw [((finite_block K n).toChan.both l).out_test p hf,((full_chan K).both l).out_test p hf]
  exact hn L l
end Codes.Channel
