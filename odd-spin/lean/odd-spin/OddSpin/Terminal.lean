module

public import OddSpin.Duhamel

@[expose] public section
open ProbabilityTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # The log-cosh terminal condition -/

def full : Coeff := ⟨1,zero_le_one,le_rfl⟩

@[simp] lemma full_val : full.val = 1 := rfl

lemma terminal_wt (m : ℝ) : terminal.wt m = tiltWeight m := by
  ext z
  rw [Leaf.wt,tiltWeight,rpow_def_of_pos (cosh_pos z),mul_comm]; rfl

lemma terminal_one : terminal.wt 1 = cosh := by simp [terminal_wt,tiltWeight,funext_iff]

lemma egcosh : EG cosh := terminal_one ▸ terminal.egwt 1

lemma egexp (a : ℝ) : EG (fun x => exp (a*x)) :=
  eg_exp (by fun_prop) (abs_nonneg a) fun x => by
    apply (le_abs_self _).trans
    rw [abs_mul]; linarith [abs_nonneg a]

lemma H_exp_at_zero {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    H t (fun x => exp (a*x)) 0 = exp (t*a^2/2) := by
  rw [H_eq ht (egexp a).cont]
  have he := congrFun (mgf_id_gaussianReal (μ := 0) (v := t.toNNReal)) a
  simpa only [zero_add,mgf,normal,id_eq,coe_toNNReal _ ht,zero_mul] using he

lemma H_cosh {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : H t cosh x = exp (t/2)*cosh x := by
  have he : H t cosh x =
      H t (fun z => (exp x/2)*exp (1*z) + (exp (-x)/2)*exp (-1*z)) 0 := by
    rw [H_eq ht continuous_cosh,H_eq ht (by fun_prop)]
    congr 1
    ext z
    simp only [cosh_eq,neg_add,exp_add,one_mul,neg_one_mul,zero_add]
    ring
  rw [he,H_add _ _ ((eg_const _).mul (egexp 1)) ((eg_const _).mul (egexp (-1))),
    H_mul,H_mul,H_exp_at_zero ht,H_exp_at_zero ht,cosh_eq]
  norm_num; ring

def Leaf.shift (l : Leaf) (C : ℝ) : Leaf where
  F x := l.F x + C
  u := l.u
  v := l.v
  w := l.w
  dF x := (l.dF x).add_const _
  du := l.du
  dv := l.dv
  cw := l.cw
  bp := l.bp
  bv := l.bv
  bw := l.bw

lemma end_step {t : ℝ} (ht : 0 ≤ t) :
    terminal.step full t = terminal.shift (t/2) := by
  apply Leaf.ext
  intro x
  rw [Leaf.log_step _ _ (by simp : full.val ≠ 0),full_val,terminal_one,H_cosh ht,div_one,
    log_mul (exp_pos _).ne' (cosh_pos _).ne',log_exp,add_comm]
  rfl

lemma Leaf.shift_step (l : Leaf) (m : Coeff) (C t : ℝ) :
    (l.shift C).step m t = (l.step m t).shift C := by
  apply Leaf.ext
  intro x
  change (l.shift C |>.step m t).F x = (l.step m t).F x + C
  by_cases hm : m.val = 0
  · simp only [step,value,hm,ite_true,shift,H_add _ _ l.egF (eg_const C),H_const]
  rw [log_step _ _ hm,log_step _ _ hm]
  have he : (l.shift C).wt m = fun z => exp (m.val*C) * l.wt m z := by
    ext z
    simp only [wt,shift,mul_add,exp_add,mul_comm]
  rw [he,H_mul,log_mul (exp_pos _).ne' (show 0 < H t (l.wt m) x from l.k0_pos m t x).ne',log_exp]
  field_simp
  ring

def norm (m v : ℝ) := terminal.k0 m v 0
lemma norm_pos (m v : ℝ) : 0 < norm m v := terminal.k0_pos _ _ _
lemma norm_eq {v : ℝ} (hv : 0 ≤ v) (m : ℝ) : norm m v = OneStep.Z m v := by
  unfold norm Leaf.k0
  rw [terminal_wt,H_eq hv (tiltWeight_cont m)]
  simp [Z]

lemma norm_one {v : ℝ} (hv : 0 ≤ v) : norm 1 v = exp (v/2) := by
  unfold norm Leaf.k0
  rw [terminal_one,H_cosh hv,cosh_zero,mul_one]

lemma tilt_eg (m : ℝ) : EG (tiltWeight m) := terminal_wt m ▸ terminal.egwt m

end
end OddSpin.Heat
