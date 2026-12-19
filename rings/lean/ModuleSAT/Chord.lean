module
public import ModuleSAT.Ray

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {D L R F₀ : ℝ → ℝ} {a b c s t u r : ℝ}

theorem lit_ratio (hr : 0 < r) (hD : Continuous D) (h0 : D 0 = 0)
    (hd : ∀ s, 0 < s → HasDerivAt D (L s - r * D s) s)
    (hl : MonotoneOn L (Set.Ici 0)) (hs : 0 < s) (ht : s < t) :
    D s * lit r t ≤ D t * lit r s := by
  have he := liftCurve_chord hr hD h0 hd hl hs ht
  have hh (u) : lit r u = (exp (u*r)-1)/exp (u*r) := by
    rw [lit,exp_neg,sub_div,div_self (Real.exp_pos _).ne',one_div]
  rw [hh,hh,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
  unfold liftCurve at he
  linarith

theorem lit_loss_deriv (r s : ℝ) :
    HasDerivAt (fun x => x*r - lit r x) (r * lit r s) s :=
  (((hasDerivAt_id' s).mul_const r).sub (lit_deriv r s)).congr_deriv (by rw [lit];ring)

/-- A bound for the area under a response curve. No Poisson limit is
    needed. Two Cauchy mean-value comparisons give the sharp coefficient. -/
theorem poisson_chord (hr : 0 < r) (ht : 0 < t)
    (hD : Continuous D) (h0 : D 0 = 0)
    (hd : ∀ s, 0 < s → HasDerivAt D (L s - r * D s) s)
    (hl : MonotoneOn L (Set.Ici 0))
    (hf : Continuous F₀) (hz : F₀ 0 = 0)
    (he : ∀ s, 0 < s → HasDerivAt F₀ (D s) s) :
    r * lit r t * F₀ t ≤ D t * (t*r - lit r t) := by
  obtain ⟨s,hs,hh⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F₀ D ht hf.continuousOn
    (fun s hs => he s hs.1) (fun u => u*r - lit r u) (fun u => r * lit r u)
    (by unfold lit;fun_prop) (fun u _ => lit_loss_deriv r u)
  rw [hz,show lit r 0 = 0 by simp [lit],zero_mul,sub_zero,sub_zero,sub_zero] at hh
  have hb := mul_le_mul_of_nonneg_left (lit_ratio hr hD h0 hd hl hs.1 hs.2)
    (sub_nonneg.mpr (lit_le r t))
  rw [← mul_assoc,hh] at hb
  apply le_of_mul_le_mul_right _ (lit_pos hr hs.1)
  linarith

end
end ModuleSAT

