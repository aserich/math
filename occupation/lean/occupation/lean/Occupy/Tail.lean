module
public import Occupy.Envelope

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

open Finset

theorem vanish {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => exp (-a*t)) atTop (𝓝 0) := by
  simpa only [neg_mul,Function.comp_def,id_eq] using tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop ha)

theorem bounds (r s : ℕ) {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    1 ≤ mass r s c u ∧ mass r s c u ≤
    1 + mass r s c 0 * weight c u := by
  have h := mul_nonpos_of_nonpos_of_nonneg (show -2*c ≤ 0 by linarith) hu
  rw [mass,mass,sum_range_succ',sum_range_succ',term_zero,term_zero,add_comm _ (1:ℝ),
    add_mul,one_mul]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold term; positivity)
  apply add_le_add le_rfl
  apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum (fun i _ => ?_)
  simp only [term,weight,mul_zero,zero_mul,exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by push_cast; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α:=ℝ) i)])) (by positivity)

theorem mass_lim (r s : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (mass r s c) atTop (𝓝 1) := by
  have t : Tendsto (weight c) atTop (𝓝 0) := by
    unfold weight
    simpa only [neg_mul] using
      vanish (show 0 < 2*c by positivity)
  have s2 : Tendsto (fun u => 1 + mass r s c 0 * weight c u) atTop (𝓝 1) := by
    simpa using (t.const_mul (mass r s c 0)).const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s2
    ((eventually_ge_atTop 0).mono (fun u hu => (bounds r s hc hu).1))
    ((eventually_ge_atTop 0).mono (fun u hu => (bounds r s hc hu).2))

theorem cut_lim {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (cut r s) atTop (𝓝 0) := by
  have t : Tendsto (fun u : ℝ => 4*r*s*exp (2*u)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))).const_mul_atTop
      (show 0 < 4*r*s by positivity)
  have d : Tendsto (disc r s) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun u => le_add_of_nonneg_left
      (sq_nonneg (r-s))) t)
  have e : Tendsto (fun u => r+s+disc r s u) atTop atTop :=
    tendsto_atTop_mono (fun u => le_add_of_nonneg_left (by positivity)) d
  exact e.const_div_atTop _

theorem pot_lim {r s : ℕ} (hr : (0:ℝ) < r) (hs : (0:ℝ) < s) {c : ℝ} (hc : 0 < c) :
    Tendsto (potential r s c) atTop (𝓝 0) := by
  have lim {a : ℝ} (ha : 0 < a) :
      Tendsto (fun u => a*(log a - log (a-cut r s u))) atTop (𝓝 0) := by
    have h := ((cut_lim hr hs).const_sub a).log (by simpa using ha.ne')
    simpa using ((h.const_sub (log a)).const_mul a)
  have h := (((lim hr).add (lim hs)).const_mul c).sub
    ((mass_lim r s hc).log one_ne_zero)
  unfold potential barrier
  simpa only [add_zero,mul_zero,log_one,sub_zero] using h

end
end Occupy

