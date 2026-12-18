module
public import Bethe.Curvature

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable {c w x y W t s L : ℝ}


theorem log_scale_bound (f df : ℝ → ℝ) (hf : ∀ u, x ≤ u → HasDerivAt f (df u) u)
    (hs : ∀ u, x ≤ u → df u * u ≤ s) (hx : 0 ≤ x) (hL : 0 ≤ L) :
    f (exp L * x) - f x ≤ s * L := by
  rcases hL.eq_or_lt with h|h
  · simp [← h]
  have ha (u : ℝ) (hu : 0 ≤ u) := le_mul_of_one_le_left hx (one_le_exp_iff.mpr hu)
  have hd (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun v => f (exp v * x)) (df (exp u * x) * (exp u * x)) u :=
    (hf _ (ha _ hu)).comp u ((hasDerivAt_exp u).mul_const x)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun v => f (exp v * x))
    (fun v => df (exp v * x) * (exp v * x)) h
    (fun v hv => (hd v hv.1).continuousAt.continuousWithinAt) (fun v hv => hd v hv.1.le)
  simp only [exp_zero,one_mul,sub_zero] at he
  exact (div_le_iff₀ h).mp (he.symm.trans_le (hs _ (ha _ hu.1.le)))

theorem g_contract (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : t ≤ x) (hL : 0 ≤ L) (hy : y ≤ exp L*x) :
    g c w y ≤ exp (exp (-rate c W t)*L)*g c w x := by
  rcases hw.eq_or_lt with hw|hw
  · simp [← hw]
  have hp := ht.trans_le hx
  have ha := log_scale_bound (fun z => log (g c w z)) (fun z => dg c w z / g c w z)
    (s:=exp (-rate c W t))
    (fun u hu => (g_diff hc hw.le u).log (g_pos hc hw (hp.trans_le hu)).ne')
    (fun u hu => by
      rw [div_mul_eq_mul_div,div_le_iff₀ (g_pos hc hw (hp.trans_le hu))]
      exact g_elastic hc hc1 hw.le hw' ht ht' (hx.trans hu)) hp.le hL
  refine (g_mono hc hw.le hy).trans ?_
  have hb := exp_le_exp.mpr (sub_le_iff_le_add.mp ha)
  rwa [exp_add,exp_log (g_pos hc hw (mul_pos (exp_pos _) hp)),exp_log (g_pos hc hw hp)] at hb

def dspin (c x : ℝ) := exp x * c / (exp x+c)^2

theorem spin_diff (hc : 0 < c) (x : ℝ) : HasDerivAt (spin c) (dspin c x) x := by
  have h := (hasDerivAt_exp x).div ((hasDerivAt_exp x).add_const c) (by dsimp; positivity)
  rw [dspin,show exp x*c = exp x*(exp x+c)-exp x*exp x by ring]
  exact h

theorem spin_scale (hc : 0 < c) (hc1 : c ≤ 1) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hy : y ≤ exp L*x) : spin c y - spin c x ≤ L := by
  have hs (u : ℝ) (hu : x ≤ u) : dspin c u * u ≤ 1 := by
    rw [dspin,div_mul_eq_mul_div,div_le_one (by positivity)]
    have h : c*u ≤ exp u := (mul_le_of_le_one_left (hx.trans hu) hc1).trans
      (by linarith only [add_one_le_exp u])
    nlinarith only [mul_le_mul_of_nonneg_left h (exp_pos u).le,show 0 ≤ exp u * c by positivity,
      sq_nonneg c]
  exact (sub_le_sub_right ((spin_strict hc).monotone hy) _).trans
    ((log_scale_bound _ _ (fun u _ => spin_diff hc u) hs hx hL).trans_eq (one_mul _))

end
end Bethe
