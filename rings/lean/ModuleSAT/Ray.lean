module
public import ModuleSAT.Tangent

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {D L R F₀ : ℝ → ℝ} {a b c s t u r : ℝ}

def lit (r s : ℝ) := 1 - exp (-(s*r))

theorem lit_nn (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ lit r s :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hr)))

theorem lit_pos (hr : 0 < r) (hs : 0 < s) : 0 < lit r s :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hs hr)))

theorem lit_le (r s : ℝ) : lit r s ≤ s*r := by
  unfold lit
  linarith [Real.one_sub_le_exp_neg (s*r)]

theorem lit_deriv (r s : ℝ) : HasDerivAt (lit r) (r * exp (-(s*r))) s := by
  exact (((hasDerivAt_id' s).mul_const r).fun_neg.exp.const_sub 1).congr_deriv (by ring)

def liftCurve (r : ℝ) (D : ℝ → ℝ) (s : ℝ) := exp (s*r) * D s

theorem liftCurve_slope (hD : Continuous D)
    (hd : ∀ s, 0 < s → HasDerivAt D (L s - r * D s) s) (ha : 0 ≤ a) (hb : a < b) :
    ∃ c ∈ Set.Ioo a b,
      (exp (b*r) - exp (a*r)) * L c = (liftCurve r D b - liftCurve r D a) * r := by
  have hf (s) (hs : s ∈ Set.Ioo a b) :
      HasDerivAt (liftCurve r D) (exp (s*r) * L s) s :=
    (((hasDerivAt_id' s).mul_const r).exp.mul (hd s (ha.trans_lt hs.1))).congr_deriv (by ring)
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (liftCurve r D)
    (fun s => exp (s*r)*L s) hb (by unfold liftCurve;fun_prop) hf
    (fun s => exp (s*r)) (fun s => exp (s*r)*r) (by fun_prop)
    (fun s _ => ((hasDerivAt_id' s).mul_const r).exp.congr_deriv (by ring))
  refine ⟨c,hc,mul_left_cancel₀ (Real.exp_pos (c*r)).ne' ?_⟩
  linarith

theorem liftCurve_chord (hr : 0 < r) (hD : Continuous D) (h0 : D 0 = 0)
    (hd : ∀ s, 0 < s → HasDerivAt D (L s - r * D s) s)
    (hl : MonotoneOn L (Set.Ici 0)) (hs : 0 < s) (ht : s < t) :
    liftCurve r D s * (exp (t*r) - 1) ≤ liftCurve r D t * (exp (s*r) - 1) := by
  obtain ⟨a,ha,he⟩ := liftCurve_slope hD hd le_rfl hs
  obtain ⟨b,hb,hf⟩ := liftCurve_slope hD hd hs.le ht
  rw [zero_mul,Real.exp_zero,show liftCurve r D 0 = 0 by simp [liftCurve,h0],sub_zero] at he
  have h := hl ha.1.le (hs.trans hb.1).le (ha.2.trans hb.1).le
  have hx := sub_nonneg.mpr (one_le_exp_iff.mpr (mul_pos hs hr).le)
  have hy := sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.le hr.le))
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)
  rw [mul_right_comm _ _ (L a),he,mul_assoc _ _ (L b),hf] at hh
  apply le_of_mul_le_mul_right _ hr
  linarith

end
end ModuleSAT

