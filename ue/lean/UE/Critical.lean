module
public import UE.Ratio

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}
variable {x z : ℝ}

theorem price_ct : Continuous price :=
  continuous_id.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

theorem ratio_ct (k : ℕ) {S : Set ℝ} (h : ∀ p ∈ S, 0 < p) :
    ContinuousOn (ratio k) S := by
  intro p hp
  exact (price_ct.continuousAt.div (continuous_id.pow k).continuousAt
    (pow_ne_zero _ (h p hp).ne')).continuousWithinAt

theorem price_pos (hz : 0 < z) : 0 < price (survival z) := by
  rw [price_trunc]
  exact mul_pos (tpos hz) (exp_pos _)

theorem ratio_decreasing (hk : 0 < k) (hz : 0 < z) (he : truncMean z = k) :
    StrictAntiOn (ratio k) (Set.Ioc 0 (survival z)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc ..) (ratio_ct _ fun _ h => h.1) ?_
  intro p hp
  rw [interior_Ioc] at hp
  obtain ⟨x,hx,rfl⟩ := param ⟨hp.1,hp.2.trans (surv hz).2⟩
  have hh : truncMean x < k := (trunc_inc hx hz (surv_inc.lt_iff_lt.mp hp.2)).trans_eq he
  rw [ratio_diff hk hx]
  have hu := (surv hx).1
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (price_pos hx)
    (sub_neg.mpr hh)) (by positivity)

theorem ratio_increasing (hk : 0 < k) (hz : 0 < z) (he : truncMean z = k) :
    StrictMonoOn (ratio k) (Set.Icc (survival z) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (ratio_ct _ fun _ h => (surv hz).1.trans_le h.1) ?_
  intro p hp
  rw [interior_Icc] at hp
  obtain ⟨x,hx,rfl⟩ := param ⟨(surv hz).1.trans hp.1,hp.2⟩
  have hh : (k:ℝ) < truncMean x := he ▸ trunc_inc hz hx (surv_inc.lt_iff_lt.mp hp.1)
  rw [ratio_diff hk hx]
  have hu := (surv hx).1
  exact mul_pos (mul_pos (price_pos hx) (sub_pos.mpr hh)) (by positivity)

theorem density_pos (hk : 0 < k) (hz : 0 < z) : 0 < density k z :=
  div_pos hz (mul_pos (by positivity) (pow_pos (surv hz).1 _))

theorem root_safe (hk : 0 < k) (hz : 0 < z) (he : truncMean z = k) :
    Safe k (density k z) := by
  rw [← ratio_root hk hz he]
  have hx := surv hz
  have hu := ratio_increasing hk hz he
  have hv := ratio_decreasing hk hz he
  constructor
  · have hh := hu (Set.left_mem_Icc.mpr hx.2.le) (Set.right_mem_Icc.mpr hx.2.le) hx.2
    simpa [ratio,price] using hh
  intro p hp
  rcases hp.1.eq_or_lt with h|h
  · rw [← h]
    simp [price,zero_pow hk.ne']
  rw [← le_div_iff₀ (pow_pos h k)]
  change _ ≤ ratio k p
  rcases le_total p (survival z) with hl|hl
  · exact hv.antitoneOn ⟨h,hl⟩ ⟨hx.1,le_rfl⟩ hl
  exact hu.monotoneOn ⟨le_rfl,hx.2.le⟩ ⟨hl,hp.2⟩ hl

theorem root_touch (hk : 0 < k) (hz : 0 < z) (he : truncMean z = k) :
    density k z * survival z ^ k = price (survival z) := by
  rw [← ratio_root hk hz he,ratio,div_mul_cancel₀ _ (pow_ne_zero _ (surv hz).1.ne')]

theorem root_half (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) :
    1/2 < price (survival z) := by
  have ht := root_two hk hz he
  have hv : 0 < exp 2 := exp_pos _
  have hs : (1+z) * exp (-z) < 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2),
      one_mul]
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (z-2)) hv.le
    rw [← exp_add,sub_add_cancel] at hu
    linarith only [hu,ht,exp_seven,mul_pos (sub_pos.mpr ht) (sub_pos.mpr exp_seven)]
  rw [price_surv]
  linarith

end
end UE

