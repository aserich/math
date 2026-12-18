module
public import Dilute.Model

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Rare reports announce the positive sign. The more frequent report has
a small negative mean, so the barycenter is exactly fair. -/
def ratio (r : ℝ) := r/(1-r)
variable {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/2))

theorem ratio_bds (hr : r ∈ Set.Icc (0:ℝ) (1/2)) :
    ratio r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg hr.1 (by linarith [hr.2]),(div_le_one (by linarith [hr.2] : 0 < 1-r)).mpr
    (by linarith [hr.2])⟩

def weights (_hr : r ∈ Set.Icc (0:ℝ) (1/2)) : Dist Bool :=
  ⟨fun i => if i then r else 1-r,by
    intro i
    cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> linarith [_hr.1,_hr.2],
   by simp⟩

def common (hr : r ∈ Set.Icc (0:ℝ) (1/2)) : Dist Bool :=
  ⟨fun i => if i then (1-ratio r)/2 else (1+ratio r)/2,by
    intro i
    have h := ratio_bds hr
    cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> linarith [h.1,h.2],
   by simp only [Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false]; ring⟩

def trial (hr : r ∈ Set.Icc (0:ℝ) (1/2)) :=
  lawOf prior (draw (weights hr) (fun i => if i then atom true else common hr))

theorem trial_eval {f : Dist Bool → ℝ} (hf : Continuous f) :
    av (trial hr) f = r * f (atom true) + (1-r)*f (common hr) := by
  rw [trial,mixture_eq _ _ _ hf]
  simp [Dist.E]
  rfl

theorem common_eval (i : Bool) : common hr i =
    if i then (1-ratio r)/2 else (1+ratio r)/2 := rfl

theorem admissible : Bary prior (trial hr) := by
  intro i
  rw [trial_eval hr (Dist.continuous_apply i),fair]
  have h : 0 < 1-r := by linarith [hr.2]
  cases i <;> norm_num [common_eval,ratio,atom_apply] <;> field_simp <;> ring

theorem mag_common : mag (common hr) = -ratio r := by
  norm_num [common_eval,mag]
  ring

theorem mag_atom : mag (atom true) = 1 := by
  norm_num [mag,atom_apply]

theorem two_marks (a t : ℝ) : Same (messages t (W a) (trial hr))
    ((2*t*r) • Selection.point (mark a 1) +
     (2*t*(1-r)) • Selection.point (mark a (-ratio r))) := by
  refine ⟨fun f hf => ?_⟩
  rw [incoming,trial_eval hr (f:=fun p => f (mark a (mag p)))
    (hf.comp ((mark_ct a).comp mag_ct)),mag_common,mag_atom]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Selection.point]
  ring

theorem site_lower {a t : ℝ} (ha : |a| ≤ 1) (ht : 0 ≤ t) :
    cost prior ((2*t*r) • Selection.point (mark a 1)) ≤
    cost prior (messages t (W a) (trial hr)) := by
  have b := messages_valid (by norm_num) (bounded ha) ht (trial hr)
  have W₁ := (Valid.point (by norm_num) (mark_ok ha (by norm_num : |(1:ℝ)| ≤ 1))).scale
    (mul_nonneg (by positivity : 0 ≤ 2*t) hr.1)
  have W₂ := (Valid.point (by norm_num) (mark_ok ha (show |-ratio r| ≤ 1 by
    rw [abs_neg,abs_of_nonneg (ratio_bds hr).1];exact (ratio_bds hr).2))).scale
    (mul_nonneg (by positivity : 0 ≤ 2*t) (by linarith [hr.2] : 0 ≤ 1-r))
  have same := (two_marks hr a t).observe_eq b.toRegular growth_score.ct prior
  rw [← cloud_eq,← cloud_eq] at same
  exact (W₁.cost_mono W₂ prior).trans_eq same.symm

def price (a r : ℝ) :=
  r^2 * phi (1+a) + 2*r*(1-r)*phi (1-a*ratio r) +
    (1-r)^2 * phi (1+a*ratio r^2)

theorem edge (a : ℝ) : energy (W a) (trial hr) = price a r := by
  have h (x : ℝ) : Continuous (fun p => phi (1 + a*x*mag p)) :=
    phi_ct.comp (continuous_const.add (continuous_const.mul mag_ct))
  have he (p : Dist Bool) := trial_eval hr (h (mag p))
  simp only [energy,batch,pair,Fin.cons_zero]
  change av _ (fun p => av _ (fun q => phi (1 + a*mag p*mag q))) = _
  simp only [he,mag_common,mag_atom]
  have hc : Continuous (fun p => r*phi (1+a*mag p*1) +
      (1-r)*phi (1+a*mag p*(-ratio r))) := by
    have hm := mag_ct
    exact (continuous_const.mul (phi_ct.comp
      (continuous_const.add ((continuous_const.mul hm).mul continuous_const)))).add
        (continuous_const.mul (phi_ct.comp
          (continuous_const.add ((continuous_const.mul hm).mul continuous_const))))
  rw [trial_eval hr hc,mag_common,mag_atom]
  simp only [price,mul_one,mul_neg,neg_mul,neg_neg,← sub_eq_add_neg, mul_assoc]
  rw [←sq]
  ring

end
end Selection.Dilute
