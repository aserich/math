module

public import OddSpin.Variation

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # The tangent inequality with no stochastic control theorem -/

lemma tangent_of_quadratic {a b g M : ℝ}
    (h : ∀ s ∈ Ioc (0:ℝ) 1, s*g ≤ (1-s)*a + s*b - a + M*s^2) :
    g ≤ b - a := by
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), g ≤ b-a + M*s := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s hs ht
    exact le_of_mul_le_mul_left (by linarith [h s ⟨hs,ht.le⟩]) (show 0 < s from hs)
  have ht : Tendsto (fun s => b-a+M*s) (𝓝[>] (0:ℝ)) (𝓝 (b-a+M*0)) :=
    (show Continuous (fun s => b-a+M*s) by fun_prop).continuousWithinAt
  simpa using ge_of_tendsto ht hh

@[simp] lemma dist₁_self (a b : ℝ) (B : ℝ → ℝ) : dist₁ a b B B = 0 := by simp [dist₁]

variable (a c s : ℝ) (B C Γ : ℝ → ℝ)

lemma mix_dist (hs : 0 ≤ s) :
    dist₁ a c (mix (1-s) s B C) B = s*dist₁ a c C B := by
  rw [dist₁,dist₁,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change |(1-s)*B t+s*C t-B t| = _
  rw [show (1-s)*B t+s*C t-B t = s*(C t-B t) by ring,abs_mul,abs_of_nonneg hs]

lemma mix_pair :
    pairing a c Γ (mix (1-s) s B C) B = s*pairing a c Γ C B := by
  rw [pairing,pairing,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold mix; ring

variable {a c s B C Γ} {v : ℝ}

theorem step_tangent (m : Coeff) (hv : 0 ≤ v) (hc : v ≤ c) (h : Stair C) :
    pairing 0 c (gamma m v) C (reference m v) ≤
      stepSite c C - stepSite c (reference m v) := by
  let R := reference m v
  have hr := stair_ref m v
  apply tangent_of_quadratic (M:=lip c * dist₁ 0 c C R ^ 2)
  intro s hs
  have hs' := sub_nonneg.mpr hs.2
  have he : 1-s+s = 1 := by ring
  have hu := step_convex hr h (hv.trans hc) hs' hs.1.le he
  have hh := step_variation m hv hc (hr.mixture h hs' hs.1.le he) hr
  rw [mix_pair,mix_dist _ _ _ _ _ hs.1.le,dist₁_self] at hh
  unfold R
  linarith [(abs_le.mp hh).1]

lemma pairing_diff (h : Continuous Γ) (hB : Profile B) (hC : Profile C) {D : ℝ → ℝ}
    (hD : Profile D) (a c : ℝ) :
    pairing a c Γ B D - pairing a c Γ C D = pairing a c Γ B C := by
  unfold pairing
  rw [← intervalIntegral.integral_sub (pairing_int h hB hD _ _) (pairing_int h hC hD _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  ring

lemma pairing_bound (h : Continuous Γ) (hB : Profile B) (hC : Profile C) (hac : a ≤ c)
    (hb : ∀ x ∈ Icc a c, |Γ x| ≤ 1) :
    |pairing a c Γ B C| ≤ dist₁ a c B C/2 := by
  unfold pairing dist₁
  rw [← Real.norm_eq_abs,← intervalIntegral.integral_div]
  refine (intervalIntegral.norm_integral_le_integral_norm hac).trans
    (intervalIntegral.integral_mono_on hac (pairing_int h hB hC _ _).norm
      ((hB.gap hC _ _).div_const _) ?_)
  intro x hx
  rw [norm_eq_abs,abs_mul,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (hb _ hx) (abs_nonneg (B x-C x))) (by norm_num)

end
end OddSpin.Heat
