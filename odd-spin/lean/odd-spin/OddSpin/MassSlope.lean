module
public import OddSpin.DenseMinimum

@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # A mass perturbation at a one-step optimum
The value formula at a *moving breakpoint* suffices. No assumption of
a strictly convex functional on the space of all distributions is used. -/

variable {k : ℕ} {m r : Coeff} {v c q : ℝ}

lemma square_tanh (x : ℝ) : tanh x^2 = tanh |x|^2 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  simp [abs_of_nonpos h]

lemma tilt_strict (hv : 0 < v) (hm : m < r) :
    gaussianMoment m v 1 < gaussianMoment r v 1 := by
  have := normal_full hv
  have hm' : m.val < r.val := hm
  apply strict_ratio (f:=fun x => tanh x^2) (μ:=normal v) (tanh_cont.pow 2)
    (tiltWeight_cont m) (tiltWeight_cont r)
    (tiltWeight_int m.property.2 _) (tiltWeight_int r.property.2 _)
    (moment_int m.property.2 v 2) (moment_int r.property.2 v 2)
    (Z_pos m.property.2 hv) (Z_pos r.property.2 hv)
  · intro x y h
    constructor
    · rw [square_tanh x,square_tanh y]
      exact pow_le_pow_left₀ (tanh_nonneg (abs_nonneg x)) (tanh_mono h) 2
    simp only [tiltWeight,rpow_def_of_pos (cosh_pos _),← exp_add,exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm'.le)
      (sub_nonneg.mpr (Real.log_le_log (cosh_pos _) (cosh_le_cosh.mpr h)))]
  refine ⟨0,1,?_,?_⟩
  · simpa using pow_pos tanh_one 2
  · have hc : 1 < cosh 1 := by simp
    simpa [tiltWeight] using rpow_lt_rpow_of_exponent_lt hc hm'

lemma terminal_slope (m : Coeff) (hv : 0 < v) :
    HasDerivAt (fun u => terminal.value m u 0)
      ((1+(m.val-1)*gaussianMoment m v 1)/2) v := by
  have h := terminal.dt_value m 0 hv
  rw [Leaf.susc,sub_add_cancel,Leaf.ratio,Leaf.k2,H_eq hv.le (terminal.eg2 m).cont,
    show terminal.k0 m v 0 = Z m v from norm_eq hv.le _] at h
  have hi : (∫ z, terminal.second m (0+z) ∂normal v) =
      Z m v + (m.val-1)*(∫ z, tiltWeight m z*tanh z^2 ∂normal v) := by
    rw [Z,← integral_const_mul,← integral_add (tiltWeight_int m.property.2 v)
      ((moment_int m.property.2 v 2).const_mul _)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Leaf.second,terminal_wt,zero_add]
    change _*(1-tanh z^2+m.val*tanh z^2) = _
    ring
  rw [hi,add_div,div_self (Z_pos m.property.2 hv).ne',mul_div_assoc] at h
  exact h

def moving (k : ℕ) (c : ℝ) (r : Coeff) (u : ℝ) :=
  terminal.value r (c*u^k) 0 - c*u^k/2 + (penalty k c/2)*((1-r.val)*u^(k+1))

lemma step_moving (k : ℕ) (hc : 0 ≤ c) (r : Coeff) (hq : q ∈ Icc (0:ℝ) 1) :
    stepCost k c r q = moving k c r q := by
  rw [stepCost,site_ref _ (mul_nonneg hc (pow_nonneg hq.1 _))
    (mul_le_of_le_one_right hc (pow_le_one₀ hq.1 hq.2)),moving]
  ring

lemma step_slope (r : Coeff) (hk : 0 < k) (hc : 0 < c) (hq : 0 < q) :
    HasDerivAt (moving k c r)
      (c*k*q^(k-1)/2*(1-r.val)*(q-gaussianMoment r (c*q^k) 1)) q := by
  have h := ((hasDerivAt_id' q).pow k).const_mul c
  have ht := (terminal_slope r (mul_pos hc (pow_pos hq k))).comp q h
  convert (ht.sub (h.div_const 2)).add
    ((((hasDerivAt_id' q).pow (k+1)).const_mul (1-r.val)).const_mul (penalty k c/2)) using 1
  · rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,penalty]
  rw [pow_succ q k]
  field_simp
  ring

namespace Reference
variable (A : Reference k)

theorem optimal_mass (hk : 0 < k) (hr : r.val < 1)
    (he : stepCost k A.c r A.q = stepCost k A.c A.m A.q) : r = A.m := by
  have hl : IsLocalMin (moving k A.c r) A.q := by
    filter_upwards [Ioo_mem_nhds A.hq.1 A.hq.2] with u hu
    rw [← step_moving _ A.hc.le _ ⟨A.hq.1.le,A.hq.2.le⟩,he,
      ← step_moving _ A.hc.le _ ⟨hu.1.le,hu.2.le⟩]
    exact A.two_level hk r ⟨hu.1.le,hu.2.le⟩
  have hz := hl.hasDerivAt_eq_zero (step_slope r hk A.hc A.hq.1)
  rw [A.cut] at hz
  have hpos : 0 < A.c*k*A.q^(k-1)/2*(1-r.val) :=
    mul_pos (div_pos (mul_pos (mul_pos A.hc (by exact_mod_cast hk))
      (pow_pos A.hq.1 _)) (by norm_num)) (sub_pos.mpr hr)
  have h' := sub_eq_zero.mp (mul_eq_zero.mp hz |>.resolve_left hpos.ne')
  rcases lt_trichotomy r A.m with h|h|h
  · linarith [tilt_strict A.hv h,A.tilt]
  · exact h
  · linarith [tilt_strict A.hv h,A.tilt]

end Reference
end
end OddSpin.Heat

