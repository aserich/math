module
public import UE.Occupied

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}
variable {x z : ℝ}

theorem density_ct (hk : 0 < k) (hz : 0 < z) : ContinuousAt (density k) z := by
  have ht := (surv hz).1
  have hs : Continuous survival :=
    continuous_const.sub (continuous_exp.comp continuous_id.neg)
  have he : Continuous (fun x => (k:ℝ)*survival x^(k-1)) := continuous_const.mul (hs.pow _)
  exact (continuousAt_id (x := z)).div he.continuousAt
    (by change (k:ℝ)*survival z^(k-1) ≠ 0; positivity)

theorem upper_exists (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hc : density k z < c) : ∃! x, z < x ∧ density k x = c := by
  have h0 : 0 < k := by omega
  have hu : UpperBranch k z := ⟨hz,he.ge⟩
  let y := z+c*k
  have hkp : (0:ℝ) < k := by positivity
  have hp := (density_pos h0 hz).trans hc
  have hy : z < y := lt_add_of_pos_right _ (mul_pos hp hkp)
  have hy' := surv (hz.trans hy)
  have hyc : c ≤ density k y := by
    have hs := hy'.1
    rw [density,le_div_iff₀ (by positivity)]
    calc
      _ ≤ c * k := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hkp.le
        (pow_le_one₀ hy'.1.le hy'.2.le)) hp.le
      _ ≤ y := le_add_of_nonneg_left hz.le
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hy.le
    (show ContinuousOn (density k) (Set.Icc z y) from fun x hx =>
      (density_ct h0 (hz.trans_le hx.1)).continuousWithinAt)
    (show c ∈ Set.Icc (density k z) (density k y) from ⟨hc.le,hyc⟩)
  have ht : z < x := hx.1.lt_of_ne (by rintro rfl; exact hc.ne h)
  exact ⟨x,⟨ht,h⟩,fun w hw => (density_inc hk hu).injOn hw.1.le ht.le (hw.2.trans h.symm)⟩

theorem near_upper (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hx : z < x) (ha : a < survival x) :
    ∃ c p, 0 < c ∧ c < density k x ∧ p ∈ Set.Ico (0:ℝ) 1 ∧ a < p ∧
      Ceiling k c (reward k c p) := by
  let r := max z (-log (1-a))
  have hr : r < x := by
    have ht : exp (-x) < 1-a := by unfold survival at ha; linarith
    have hu := Real.log_lt_log (exp_pos _) ht
    rw [log_exp] at hu
    exact max_lt hx (by linarith)
  obtain ⟨t,hl,hh⟩ := exists_between hr
  have hv : UpperBranch k z := ⟨hz,he.ge⟩
  have hle : z ≤ t := (le_max_left ..).trans hl.le
  have hp := hz.trans_le hle
  refine ⟨density k t,survival t,density_pos (by omega) hp,
    density_inc hk hv hle hx.le hh,⟨(surv hp).1.le,(surv hp).2⟩,?_,
    envelope_branch hk (hv.mono hle)⟩
  have ht := surv_inc (lt_of_le_of_lt (show -log (1-a) ≤ r from le_max_right ..) hl)
  have hg := ha.trans (surv (hz.trans hx)).2
  rwa [show survival (-log (1-a)) = a by rw [survival,neg_neg,exp_log (sub_pos.mpr hg),sub_sub_cancel]] at ht

end
end UE

