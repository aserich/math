module
public import Bethe.RegularPhases
public import Bethe.IsingPressure

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w : ℝ} {n : ℕ}

theorem continuous_side (hd : 2 < d) (hc : 0 < c) (h1 : c ≤ 1) (hw : 0 ≤ w)
    (hl : w ≤ linear d c) : value d c w = phi d c w 0 := by
  have he := (le_div_iff₀ (by linarith : 0 < d-2)).mp hl
  have hr : 1 < d := by linarith
  have h₀ : slope d c w 0 ≤ 0 := by
    simp only [slope,mul_zero,exp_zero,rho_zero]
    linarith
  have hk : curvature d w 0 ≤ 0 := by
    rw [curvature,exp_zero]
    linarith
  have hs : StrictAntiOn (slope d c w) (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (slope_continuous _ _ _).continuousOn
    intro v hv
    rw [interior_Ici] at hv
    rw [(slope_deriv d c w v).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hr) (exp_pos _))
      ((curvature_decr hr w hv).trans_le hk)
  apply Opt.value_eq
  refine ⟨le_rfl,fun v hv => ?_⟩
  rcases hv.eq_or_lt with rfl|hp
  · exact le_rfl
  refine (phi_decr hr hc hw hp fun t ht => ?_).le
  rw [← defect_zero d c w]
  exact defect_drop ht.1 (fun _ ha _ => (hs le_rfl ha.le ha).trans_le h₀)

theorem unstable (hd : 2 < d) (hc : 0 < c) (hw : 0 ≤ w)
    (hl : linear d c < w) : phi d c w 0 < value d c w := by
  have he := (div_lt_iff₀ (by linarith : 0 < d-2)).mp hl
  have hr : 1 < d := by linarith
  have h₀ : 0 < slope d c w 0 := by
    simp only [slope,mul_zero,exp_zero,rho_zero]
    linarith
  have hh := (slope_continuous d c w).continuousAt (lt_mem_nhds h₀)
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp hh
  refine lt_of_lt_of_le (phi_incr hr hc hw hp ?_) (below_value hr hc hw hp.le)
  intro v hv
  have hh' : defect d c w 0 < defect d c w v := by
    refine defect_rise hv.1 (fun t ha hb => hs ?_)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]
    exact hb.trans hv.2
  rwa [defect_zero] at hh'

theorem small_q_transition (hn : 3 ≤ n) (hc : 0 < c) (h1 : c ≤ 1) (hw : 0 ≤ w) :
    ((tree n hw).bethe c = (tree n hw).B₀ c ↔ w ≤ linear n c) ∧
    ((tree n hw).B₀ c < (tree n hw).bethe c ↔ linear n c < w) := by
  have hd : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n from hn)
  have he := normalized (n:=n) (by omega) hc hw
  have hf := floor hc hw n
  rcases le_or_gt w (linear n c) with h|h
  · have hh := continuous_side hd hc h1 hw h
    exact ⟨iff_of_true (by linarith) h,iff_of_false (by linarith) h.not_gt⟩
  have hh := unstable hd hc hw h
  exact ⟨iff_of_false (by linarith) h.not_ge,iff_of_true (by linarith) h⟩

theorem ising_threshold (hn : 3 ≤ n) (hw : 0 ≤ w) :
    ((tree n hw).bethe 1 = (tree n hw).B₀ 1 ↔ (n-1 : ℝ)*tanh (Ising.J w) ≤ 1) ∧
    ((tree n hw).B₀ 1 < (tree n hw).bethe 1 ↔ 2/(n-2:ℝ) < w) ∧
    ((n-1 : ℝ)*tanh (Ising.J w) = 1 ↔ w = 2/(n-2:ℝ)) := by
  have hd : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n from hn)
  have he := small_q_transition hn one_pos le_rfl hw
  have ht : tanh (Ising.J w) = w/(2+w) := Ising.tau_eq hw
  have hs : linear n 1 = 2/(n-2:ℝ) := by norm_num [linear]
  rw [ht,← mul_div_assoc,he.1,he.2,hs]
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by linarith),div_eq_iff (by positivity),
    eq_div_iff (by linarith)]
  exact ⟨⟨by intro h;linarith,by intro h;linarith⟩,Iff.rfl,
    ⟨by intro h;linarith,by intro h;linarith⟩⟩

end
end Bethe.Regular
