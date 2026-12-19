module

public import OddSpin.HeatLimit

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Tangent and two-endpoint remainder on the closed profile domain -/

variable {B C R : ℝ → ℝ} {c v : ℝ}

lemma limit_estimate {u w : ℕ → ℝ} {z : ℝ} (hw : Tendsto w atTop (𝓝 0))
    (he : ∀ n, |u n-z| ≤ w n) : Tendsto u atTop (𝓝 z) :=
  tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hw (fun _ => dist_nonneg) (fun n => (dist_eq _ _).trans_le (he n)))

lemma limit_dist (h : CDF B) (k : CDF C) (hc : 0 ≤ c) :
    Tendsto (fun n => dist₁ 0 c (quant n B) (quant n C)) atTop (𝓝 (dist₁ 0 c B C)) := by
  have ht := (h.approx hc).add (k.approx hc)
  rw [zero_add] at ht
  apply limit_estimate ht
  intro n
  have i := (h.stairs n).toProfile
  have j := (k.stairs n).toProfile
  have l₁ := i.triangle h.toProfile j hc
  have l₂ := h.triangle k.toProfile j hc
  have l₃ := h.triangle i k.toProfile hc
  have l₄ := i.triangle j k.toProfile hc
  rw [dist₁_comm _ _ C _] at l₂
  rw [dist₁_comm _ _ B (quant n B)] at l₃
  rw [abs_le]
  constructor <;> linarith

lemma limit_dist_ref (h : CDF B) (k : Profile R) (hc : 0 ≤ c) :
    Tendsto (fun n => dist₁ 0 c (quant n B) R) atTop (𝓝 (dist₁ 0 c B R)) := by
  apply limit_estimate (h.approx hc)
  intro n
  have h' := (h.stairs n).toProfile
  have l₁ := h'.triangle h.toProfile k hc
  have l₂ := h.triangle h' k hc
  rw [dist₁_comm _ _ B (quant n B)] at l₂
  rw [abs_le]
  constructor <;> linarith

lemma limit_pair_ref (h : CDF B) (k : Profile R) (m : Coeff) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    Tendsto (fun n => pairing 0 c (gamma m v) (quant n B) R) atTop
      (𝓝 (pairing 0 c (gamma m v) B R)) := by
  apply limit_estimate (h.approx hc)
  intro n
  rw [pairing_diff (gamma_cont _ _) (h.stairs n).toProfile h.toProfile k]
  apply (pairing_bound (gamma_cont _ _) (h.stairs n).toProfile h.toProfile hc
    (fun _ ht => gamma_abs m hv ht.1)).trans
  linarith [dist₁_nonneg (quant n B) B hc]

lemma limit_pair (h : CDF B) (k : CDF C) (m : Coeff) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    Tendsto (fun n => pairing 0 c (gamma m v) (quant n B) (quant n C)) atTop
      (𝓝 (pairing 0 c (gamma m v) B C)) := by
  have h' := (limit_pair_ref h h.toProfile m hv hc).sub
    (limit_pair_ref k h.toProfile m hv hc)
  rw [pairing_diff (gamma_cont _ _) h.toProfile k.toProfile h.toProfile] at h'
  exact h'.congr' (Eventually.of_forall fun n =>
    pairing_diff (gamma_cont _ _) (h.stairs n).toProfile (k.stairs n).toProfile h.toProfile _ _)

theorem site_step (hc : 0 ≤ c) (h : CDF B) (h' : Stair B) : site c B = stepSite c B := by
  have hs := le_of_tendsto_of_tendsto
    (((h.tendsto_site hc).sub (tendsto_const_nhds (x:=stepSite c B))).abs)
    ((h.approx hc).div_const 2) (Eventually.of_forall fun n => step_lip (h.stairs n) h' hc)
  simpa [sub_eq_zero] using hs

theorem site_ref (m : Coeff) (hv : 0 ≤ v) (hc : v ≤ c) :
    site c (reference m v) = terminal.value m v 0 + (c-v)/2 := by
  rw [site_step (hv.trans hc) (CDF.reference m v) (stair_ref _ _)]
  exact ref_value m v c hv hc

theorem site_lip (h : CDF B) (k : CDF C) (hc : 0 ≤ c) :
    |site c B - site c C| ≤ dist₁ 0 c B C/2 :=
  le_of_tendsto_of_tendsto (((h.tendsto_site hc).sub (k.tendsto_site hc)).abs)
    ((limit_dist h k hc).div_const 2)
    (Eventually.of_forall fun n => step_lip (h.stairs n) (k.stairs n) hc)

theorem tangent (m : Coeff) (hv : 0 ≤ v) (hc : v ≤ c) (h : CDF B) :
    pairing 0 c (gamma m v) B (reference m v) ≤ site c B - site c (reference m v) := by
  have hh := hv.trans hc
  rw [site_step hh (CDF.reference m v) (stair_ref _ _)]
  exact le_of_tendsto_of_tendsto (limit_pair_ref h (stair_ref m v).toProfile m hv hh)
    ((h.tendsto_site hh).sub_const _) (Eventually.of_forall fun n => step_tangent m hv hc (h.stairs n))

theorem variation (m : Coeff) (hv : 0 ≤ v) (hc : v ≤ c) (h : CDF B) (k : CDF C) :
    |site c B - site c C - pairing 0 c (gamma m v) B C| ≤
      lip c * (dist₁ 0 c B (reference m v) + dist₁ 0 c C (reference m v))*dist₁ 0 c B C := by
  have hh := hv.trans hc
  have hr := (stair_ref m v).toProfile
  exact le_of_tendsto_of_tendsto
    ((((h.tendsto_site hh).sub (k.tendsto_site hh)).sub (limit_pair h k m hv hh)).abs)
    ((((limit_dist_ref h hr hh).add (limit_dist_ref k hr hh)).const_mul _).mul (limit_dist h k hh))
    (Eventually.of_forall fun n => step_variation m hv hc (h.stairs n) (k.stairs n))

end
end OddSpin.Heat
