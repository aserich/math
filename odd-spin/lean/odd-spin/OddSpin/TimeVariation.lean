module
public import OddSpin.GaussianGame

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica Clock

/-! # The moving trial in the time variation

All first-order estimates use just the fixed optimal reference.
The two moving endpoints are covered by the same Duhamel estimate.
-/

namespace Reference
variable {k : ℕ} (A : Reference k) {q w : ℝ → ℝ} {h : ℝ} (E : Set ℝ)

def gapToRef (w : ℝ → ℝ) :=
  dist₁ 0 A.c (law 1 A.c w) (reference A.m A.v)

lemma gap_pow (hk : 0 < k) (hq : Profile q) :
    A.gapToRef (fun t => q t^k) ≤ A.c*(k*diff q A.star) := by
  rw [gapToRef,law_pow,A.star_dist hk]
  exact law_bound k A.hc.le hq A.star_cdf.toProfile

lemma gap_le (hw : Profile w) (hq : Profile q) :
    A.gapToRef w ≤ A.c * diff w q + A.gapToRef q := by
  refine ((hw.law 1 A.c).triangle (hq.law 1 A.c).toProfile (CDF.reference A.m A.v).toProfile
    A.hc.le).trans (add_le_add ?_ le_rfl)
  simpa using law_bound 1 A.hc.le hw hq

lemma bias_algebra (hq : Profile q) (hw : Profile w) :
    bias E (A.influence q w) = bias E (charge k A.c q w) - bias E (A.fieldCost w) := by
  have h₁ := charge_int k A.c hq hw
  have h₂ := A.fieldCost_int hw
  unfold influence bias
  rw [integral_sub h₁ h₂,integral_sub h₁.integrableOn h₂.integrableOn]
  ring

lemma pairing_move (hw : Profile w) (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    pairing 0 A.c (gamma A.m A.v) (law 1 A.c (reindex (move E h) w)) (law 1 A.c w) =
      -(h*bias E (A.fieldCost w))/2 := by
  have hw' := compose (move E h) hw
  rw [law,law,cdf_pair unit A.hc.le (hw'.lev _ _) (hw.lev _ _)
    (hw'.levels _ A.hc.le) (hw.levels _ A.hc.le)]
  change ((∫ t, A.fieldCost w t ∂unit) - ∫ t, A.fieldCost w ((move E h).s.symm t) ∂unit)/2 = _
  rw [change E hh (A.fieldCost_meas hw) (A.fieldCost_int hw)]
  ring

lemma time_bound (hq : Profile q) (hw : Profile w) (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    |model k A.c (reindex (move E h) q) (reindex (move E h) w) -
      model k A.c q w - h*bias E (A.influence q w)/2| ≤
      lip A.c * (A.c*(h*mass E)+2*A.gapToRef w) * (A.c*(h*mass E)) := by
  have hw' := compose (move E h) hw
  have hd := change_size E hh hw 1 A.hc.le
  have hl := (hw'.law 1 A.c).triangle (hw.law 1 A.c).toProfile
    (CDF.reference A.m A.v).toProfile A.hc.le
  have ht := variation A.m A.hv.le A.le_c (hw'.law 1 A.c) (hw.law 1 A.c)
  rw [A.pairing_move E hw hh] at ht
  have he : (∫ t, charge k A.c (reindex (move E h) q) (reindex (move E h) w) t ∂unit) =
      (∫ t, charge k A.c q w t ∂unit) + h*bias E (charge k A.c q w) :=
    change E hh (charge_meas _ _ hq hw) (charge_int _ _ hq hw)
  rw [model,model,he,A.bias_algebra E hq hw]
  refine le_trans (le_trans ?_ ht) ?_
  · exact le_of_eq (congrArg abs (by ring))
  unfold gapToRef
  have hp := lip_pos A.hc.le
  refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hd,hl]) hp.le) hd
    (dist₁_nonneg _ _ A.hc.le) ?_
  exact mul_nonneg hp.le (add_nonneg (mul_nonneg A.hc.le (mul_nonneg hh.1.le (mass_nn E)))
    (mul_nonneg (by norm_num) (dist₁_nonneg _ _ A.hc.le)))

def driftError (h : ℝ) (E : Set ℝ) (q : ℝ → ℝ) :=
  2 * lip A.c * (A.c * (h*mass E) + 2 * A.gapToRef (fun t => q t^k)) * A.c

lemma moved (hq : Profile q) (hw : Profile w) (hh : h ∈ Ioo (0:ℝ) (1/2))
    {r : ℝ} (hu : 0 ≤ model k A.c (reindex (move E h) q) (reindex (move E h) w) -
      model k A.c q w + r*(h*mass E)) :
    -bias E (fun t => A.defect (q t)) ≤ (A.driftError h E q + 2*r)*mass E +
      (4*A.c + 4*lip A.c*A.c^2*mass E)*diff w (fun t => q t^k) := by
  have h₁ := (abs_le.mp (A.time_bound E hq hw hh)).2
  have h₂ := A.gap_le hw (hq.powers k)
  have h₃ := (bias_dist E (A.influence_int hq hw) (A.influence_int hq (hq.powers k))).trans
    (mul_le_mul_of_nonneg_left (A.influence_lip hq hw (hq.powers k)) (by norm_num))
  rw [A.influence_pow] at h₃
  have hn := mul_nonneg (mul_nonneg (lip_pos A.hc.le).le A.hc.le) (mul_nonneg hh.1.le (mass_nn E))
  unfold driftError
  apply le_of_mul_le_mul_left _ hh.1
  linarith only [hu,h₁,mul_le_mul_of_nonneg_left h₂ hn,mul_le_mul_of_nonneg_left
    (abs_le.mp h₃).2 hh.1.le]

end Reference
end
end OddSpin.Heat

