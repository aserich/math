module
public import OddSpin.StarLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-!
## A mean-value bound on every subinterval integrates

Use the same slack on *normalized* secants, then bisect. The sum
of the errors is thus at most the initial slack, regardless of how
many intervals were needed. No derivative of the limiting response
is assumed.
-/

open Set

lemma integrate_chords {F g : ℝ → ℝ} {C : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      ∃ v ∈ Icc s t, |(F t - F s) - (t-s)*g v| ≤ (t-s)*C) :
    |(F 1 - F 0) - ∫ t in (0:ℝ)..1, g t| ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  have hi {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      IntervalIntegrable g volume s t :=
    (hg.mono (by rw [uIcc_of_le hst];exact Icc_subset_Icc hs ht)).intervalIntegrable
  have hd' (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
      (hl : t-s < 2^n*δ) :
      |(F t - F s) - ∫ u in s..t, g u| ≤ (t-s)*(C+ε) := by
    induction n generalizing s t with
    | zero =>
      simp only [pow_zero,one_mul] at hl
      obtain ⟨v,hv,hv'⟩ := h s t hs hst ht
      have hb : ∀ u ∈ uIoc s t, ‖g v - g u‖ ≤ ε := by
        intro u hu
        rw [uIoc_of_le hst] at hu
        have hdist : dist v u < δ := by
          rw [Real.dist_eq,abs_lt];constructor <;> linarith [hv.1,hv.2,hu.1,hu.2]
        rw [←dist_eq_norm]
        exact (hd _ ⟨hs.trans hv.1,hv.2.trans ht⟩ _ ⟨hs.trans hu.1.le,hu.2.trans ht⟩ hdist).le
      have ha := intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=fun u => g v - g u) hb
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hi hs hst ht),
        intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hst)] at ha
      rw [mul_add,mul_comm _ ε]
      exact (abs_sub_le _ _ _).trans (add_le_add hv' ha)
    | succ n ih =>
      let u := (s+t)/2
      have hu₁ : s ≤ u := by unfold u;linarith
      have hu₂ : u ≤ t := by unfold u;linarith
      rw [pow_succ] at hl
      have h₁ := ih s u hs hu₁ (hu₂.trans ht) (by unfold u;linarith)
      have h₂ := ih u t (hs.trans hu₁) hu₂ ht (by unfold u;linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi hs hu₁ (hu₂.trans ht)) (hi (hs.trans hu₁) hu₂ ht),abs_le]
      constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  simpa only [sub_zero,one_mul] using hd' n 0 1 le_rfl zero_le_one le_rfl
    (by simpa using (div_lt_iff₀ hδ).mp hn)

end
end OddSpin.Layer
