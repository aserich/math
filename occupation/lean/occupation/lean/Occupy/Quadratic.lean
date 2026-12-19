module
public import Occupy.Weights

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

/-- The factor 1/2 is needed in both applications. Use the Cauchy
    mean value theorem with the centered square as denominator. -/
theorem quadratic {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∀ᶠ u in 𝓝 x, HasDerivAt f (g u) u) (hg : HasDerivAt g z x)
    (fx : f x = 0) (gx : g x = 0) (ha : z < 2*a) :
    ∃ δ > 0, ∀ u, |u-x| ≤ δ → f u ≤ a*(u-x)^2 := by
  have he := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds ha)
  obtain ⟨δ,hδ,hi⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hf.and (eventually_nhdsWithin_iff.mp he))
  refine ⟨δ,hδ,?_⟩
  intro u hu
  by_cases ux : u = x
  · simp [ux,fx]
  let q := fun t => (t-x)^2
  let dq := fun t => 2*(t-x)
  have dq' (t : ℝ) : HasDerivAt q (dq t) t := by
    simpa [q,dq] using! (((hasDerivAt_id' t).sub_const x).pow 2)
  have hg' (t) (ht : |t-x| ≤ δ) :=
    hi (show t ∈ Metric.closedBall x δ from Metric.mem_closedBall.mpr (Real.dist_eq _ _ ▸ ht))
  have step (b c : ℝ) (bc : b < c) (hb : |b-x| ≤ δ) (hc : |c-x| ≤ δ) :
      ∃ t ∈ Set.Ioo b c, |t-x| ≤ δ ∧ (q c-q b)*g t = (f c-f b)*dq t := by
    have hsub {t} (ht : t ∈ Set.Icc b c) : |t-x| ≤ δ :=
      abs_le.mpr ⟨(abs_le.mp hb).1.trans (sub_le_sub_right ht.1 _),
        (sub_le_sub_right ht.2 _).trans (abs_le.mp hc).2⟩
    obtain ⟨t,ht,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g bc
      (fun t ht => (hg' t (hsub ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (hg' t (hsub (Set.Ioo_subset_Icc_self ht))).1) q dq
      (fun t _ => (dq' t).continuousAt.continuousWithinAt) (fun t _ => dq' t)
    exact ⟨t,ht,hsub (Set.Ioo_subset_Icc_self ht),eq⟩
  have hxx : |x-x| ≤ δ := by simpa using hδ.le
  obtain ⟨t,ht,ne,eq⟩ : ∃ t, |t-x| ≤ δ ∧ t ≠ x ∧ (u-x)^2*g t = f u*(2*(t-x)) := by
    rcases lt_or_gt_of_ne ux with h|h
    · obtain ⟨t,ht,hg,eq⟩ := step u x h hu hxx
      exact ⟨t,hg,ht.2.ne,by simpa [q,dq,fx] using eq⟩
    obtain ⟨t,ht,hg,eq⟩ := step x u h hxx hu
    exact ⟨t,hg,ht.1.ne',by simpa [q,dq,fx] using eq⟩
  have gt := (hg' t ht).2 (Set.mem_compl_singleton_iff.mpr ne)
  change slope g x t < 2*a at gt
  rw [slope_def_field,gx,sub_zero] at gt
  have ee : f u = (g t/(t-x))*(u-x)^2/2 := by
    have hn := sub_ne_zero.mpr ne
    field_simp
    linarith only [eq]
  rw [ee]
  linarith only [mul_le_mul_of_nonneg_right gt.le (sq_nonneg (u-x))]
end
end Occupy
