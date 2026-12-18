module
public import Bethe.Variation

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Channel Filter Topology
open scoped Classical

variable {c w x y u v x' y' u' v' : ℝ}


/-- Response in the log odds coordinate with the a priori multiplicity removed. -/
def g (c w x : ℝ) := log (((1+w)*exp x+c)/(exp x+c+w))

theorem g_shift (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) :
    g c w x = shift c w (spin c x) := by
  unfold g shift plus minus spin
  congr 1
  have hp : 0 < 1+w*(1-exp x/(exp x+c))/c := minus_pos hc hw (spin_unit hc _)
  rw [div_eq_div_iff (by positivity) hp.ne']
  field_simp
  ring

@[simp] theorem g_zero (c w : ℝ) : g c w 0 = 0 := by
  simp only [g,exp_zero,mul_one,add_right_comm (1:ℝ) w c]
  rcases eq_or_ne (1+c+w) 0 with h|h
  · simp [h]
  rw [div_self h,log_one]

@[simp] theorem g_null (c x : ℝ) : g c 0 x = 0 := by
  simp only [g,add_zero,one_mul]
  rcases eq_or_ne (exp x+c) 0 with h|h
  · simp [h]
  rw [div_self h,log_one]

theorem g_mono (hc : 0 < c) (hw : 0 ≤ w) : Monotone (g c w) := by
  intro x y h
  rw [g_shift hc hw,g_shift hc hw]
  exact shift_mono hc hw (spin_unit hc _) (spin_unit hc _) ((spin_strict hc).monotone h)

theorem g_nn (hc : 0 < c) (hw : 0 ≤ w) (hx : 0 ≤ x) : 0 ≤ g c w x :=
  (g_zero c w).symm.trans_le (g_mono hc hw hx)

theorem g_pos (hc : 0 < c) (hw : 0 < w) (hx : 0 < x) : 0 < g c w x := by
  apply log_pos
  rw [one_lt_div (by positivity : 0 < exp x+c+w)]
  nlinarith only [mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hx) hw]

theorem g_le (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) : g c w x ≤ log (1+w) := by
  rw [g_shift hc hw]
  have ht := shift_mono hc hw (spin_unit hc x) (show UnitProb 1 from ⟨zero_le_one,le_rfl⟩) (spin_lt hc x).le
  simpa [shift,plus,minus] using ht

theorem g_abs (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) :
    |g c w x| ≤ log (1+w) + log (1+w/c) := by
  rw [g_shift hc hw]
  exact shift_bound hc hw (spin_unit hc _)

theorem g_tendsto {I : Type*} {l : Filter I} {f v : I → ℝ}
    (hc : 0 < c) (hw : 0 ≤ w) (hf : Tendsto f l (𝓝 x)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => g c (v i) (f i)) l (𝓝 (g c w x)) := by
  have he := (continuous_exp.tendsto x).comp hf
  exact (((((hv.const_add 1).mul he).add_const c).div ((he.add_const c).add hv)
    (by positivity)).log (by positivity))

theorem Fit.send_inner (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v)
    (h0 : 0 < x) (h1 : x < 1) : 0 < u ∧ u < 1 := by
  have hm := Channel.pos hc hw h.hu h.hv
  have hp : 0 < u * plus w v := h.left ▸ mul_pos h0 hm
  have hn : (1-x)*M c w u v = (1-u)*minus c w v := posterior h.left false
  have hr : 0 < (1-u)*minus c w v := hn ▸ mul_pos (sub_pos.mpr h1) hm
  exact ⟨pos_of_mul_pos_left hp (plus_pos hw h.hv).le,
    sub_pos.mp (pos_of_mul_pos_left hr (minus_pos hc hw h.hv).le)⟩

theorem Fit.odds (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v)
    (h0 : 0 < x) (h1 : x < 1) : logOdds c x = logOdds c u + shift c w v := by
  obtain ⟨ha,hb⟩ := h.send_inner hc hw h0 h1
  have hh := spin_shift hc hw h.hv (logOdds c u)
  rw [spin_odds hc ha hb,← h.left] at hh
  exact congrArg (logOdds c) (mul_right_cancel₀ (Channel.pos hc hw h.hu h.hv).ne' hh).symm |>.trans
    (odds_spin hc _)

end
end Bethe
