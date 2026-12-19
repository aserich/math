module

public import OddSpin.DenseTangent

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # The replica-symmetric overlap

At coefficient one all cuts give the same observable. Both the
complement and the derivative have short hyperbolic-secant formulas.
-/

def sech (x : ℝ) := (cosh x)⁻¹

lemma sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (cosh_pos _)

lemma sech_le (x : ℝ) : sech x ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh _)

lemma sech_sq (x : ℝ) : sech x ^ 2 = 1 - tanh x ^ 2 := by
  rw [tanh_eq_sinh_div_cosh]
  have := cosh_pos x
  unfold sech
  field_simp
  linarith [cosh_sq_sub_sinh_sq x]

lemma sech_deriv (x : ℝ) : HasDerivAt sech (-(sech x*tanh x)) x := by
  rw [tanh_eq_sinh_div_cosh]
  unfold sech
  convert (hasDerivAt_cosh x).inv (cosh_pos x).ne' using 1
  have := cosh_pos x
  field_simp

lemma eg_sech : EG sech := EG.bdd
  (continuous_iff_continuousAt.mpr fun x => (sech_deriv x).continuousAt)
    (fun x => by rw [abs_of_pos (sech_pos x)]; exact sech_le _)

variable {v t : ℝ}

lemma tilted_full {f : Leaf → ℝ → ℝ} (hf : EG (f terminal))
    (he : ∀ C, f (terminal.shift C) = f terminal) (hv : 0 ≤ v) (_ht : 0 ≤ t) :
    split f full v t =
      H t (fun x => cosh x * f terminal x) 0 / exp (t/2) := by
  have hn : norm full v = exp (v/2) := norm_one hv
  unfold split
  split
  · rename_i h
    rw [end_step (sub_nonneg.mpr h),he,hn]
    have hk : terminal.k0 full (v-t) = fun z => exp ((v-t)/2)*cosh z := by
      ext z; rw [Leaf.k0,full_val,terminal_one,H_cosh (sub_nonneg.mpr h)]
    simp only [hk,mul_assoc]
    rw [H_mul,show v/2=(v-t)/2+t/2 by ring,exp_add]
    field_simp
  rename_i h
  have h' : tiltWeight (full.val-1) = fun _ => 1 := by ext; simp [tiltWeight]
  simp only [h',one_mul]
  rw [H_add_time hv (sub_nonneg.mpr (le_of_not_ge h)) (egcosh.mul hf),show v+(t-v)=t by ring,
    hn,show v/2 = (v-t)/2+t/2 by ring,exp_add]
  field_simp

def Q := gamma full 0
def qd := curvature full 0

lemma rs_gamma (hv : 0 ≤ v) (ht : 0 ≤ t) : gamma full v t = Q t := by
  unfold Q gamma
  rw [tilted_full (f:=fun l x => l.u x^2) (terminal.egu.pow 2) (fun _ => rfl) hv ht,
    tilted_full (f:=fun l x => l.u x^2) (terminal.egu.pow 2) (fun _ => rfl) (le_refl _) ht]

lemma rs_curv (hv : 0 ≤ v) (ht : 0 ≤ t) : curvature full v t = qd t := by
  unfold qd curvature
  rw [tilted_full (f:=fun l x => l.v x^2) (terminal.egv.pow 2) (fun _ => rfl) hv ht,
    tilted_full (f:=fun l x => l.v x^2) (terminal.egv.pow 2) (fun _ => rfl) (le_refl _) ht]

lemma Q_formula (ht : 0 ≤ t) : Q t = 1 - exp (-(t/2))*H t sech 0 := by
  unfold Q gamma
  rw [tilted_full (f:=fun l x => l.u x^2) (terminal.egu.pow 2) (fun _ => rfl) (le_refl _) ht]
  have he : (fun z => cosh z * terminal.u z ^ 2) = fun z => cosh z - sech z := by
    ext z
    change cosh z * tanh z^2 = _
    have h := sech_sq z
    have hc : cosh z * sech z = 1 := mul_inv_cancel₀ (cosh_pos _).ne'
    linarith [congrArg (cosh z * ·) h,congrArg (· * sech z) hc]
  rw [he,H_sub _ _ egcosh eg_sech,H_cosh ht,cosh_zero,exp_neg]
  field_simp

lemma qd_formula (ht : 0 ≤ t) :
    qd t = exp (-(t/2))*H t (fun z => sech z^3) 0 := by
  unfold qd curvature
  rw [tilted_full (f:=fun l x => l.v x^2) (terminal.egv.pow 2) (fun _ => rfl) (le_refl _) ht]
  have he : (fun z => cosh z * terminal.v z ^ 2) = fun z => sech z^3 := by
    ext z
    change cosh z * (1-tanh z^2)^2 = _
    rw [← sech_sq]
    have hc : cosh z * sech z = 1 := mul_inv_cancel₀ (cosh_pos _).ne'
    linarith only [congrArg (· * sech z ^ 3) hc]
  rw [he,exp_neg,inv_mul_eq_div]

lemma Q_cont : Continuous Q := gamma_cont _ _
lemma qd_cont : Continuous qd := curv_cont _ _
@[simp] lemma Q_zero : Q 0 = 0 := gamma_zero _ le_rfl
@[simp] lemma qd_zero : qd 0 = 1 := by simp [qd_formula le_rfl,sech]

lemma Q_deriv (ht : 0 < t) : HasDerivAt Q (qd t) t := gamma_deriv _ le_rfl ht

lemma qd_pos (ht : 0 ≤ t) : 0 < qd t := by
  rw [qd_formula ht]
  exact mul_pos (exp_pos _) (H_pos _ _ (eg_sech.pow 3) (fun z => pow_pos (sech_pos _) _))

lemma qd_le (ht : 0 ≤ t) : qd t ≤ exp (-(t/2)) := by
  rw [qd_formula ht]
  have h := H_mono t 0 (eg_sech.pow 3) (eg_const 1)
    (fun z => pow_le_one₀ (sech_pos z).le (sech_le z))
  rw [H_const] at h
  exact mul_le_of_le_one_right (exp_pos _).le h

lemma Q_lower (ht : 0 ≤ t) : 1 - exp (-(t/2)) ≤ Q t := by
  rw [Q_formula ht]
  have h := H_mono t 0 eg_sech (eg_const 1) sech_le
  rw [H_const] at h
  exact sub_le_sub_left (mul_le_of_le_one_right (exp_pos _).le h) _

lemma Q_lt (ht : 0 ≤ t) : Q t < 1 := by
  rw [Q_formula ht]
  exact sub_lt_self _ (mul_pos (exp_pos _) (H_pos _ _ eg_sech sech_pos))

lemma Q_pos (ht : 0 < t) : 0 < Q t :=
  lt_of_lt_of_le (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (Q_lower ht.le)

end
end OddSpin.Heat
