module
public import Bethe.GWMessageMean

@[expose] public section
namespace Bethe.GW.Data
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W c w : ℝ} (D : Data W) [D.Positive] (hw : 0 ≤ w) {ξ : Law}

theorem finite_messages (hc : 0 < c) (hν : D.offspring ≠ ∞)
    (h : (D.activity hw).R c ξ = ξ.μ) : messageMean ξ ≠ ∞ := by
  rw [D.fixed_mean hw hc h]
  apply ENNReal.mul_ne_top hν
  have he := lintegral_mono (μ:=ξ.μ) (fun u => ENNReal.ofReal_le_ofReal (g_le hc hw u))
  rw [lintegral_const,measure_univ,mul_one] at he
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top he

theorem only_quiet (hc : 0 < c) (hν : D.offspring ≠ ∞)
    (hs : D.offspring * ENNReal.ofReal (ResponseBound.rate c w) < 1)
    (h : (D.activity hw).R c ξ = ξ.μ) : ξ = quiet := by
  have hb : (∫⁻ u, ENNReal.ofReal (g c w u) ∂ξ.μ) ≤
      ENNReal.ofReal (ResponseBound.rate c w) * messageMean ξ := by
    rw [messageMean,← lintegral_const_mul _ (show Measurable ENNReal.ofReal from
      (measurable_id (α:=ℝ)).ennreal_ofReal)]
    refine lintegral_mono_ae ?_
    filter_upwards [ξ.nonneg] with u hu
    rw [← ENNReal.ofReal_mul (ResponseBound.nonnegative hc hw)]
    exact ENNReal.ofReal_le_ofReal (ResponseBound.contraction hc hw hu)
  have he := (D.fixed_mean hw hc h).trans_le (mul_le_mul_right hb D.offspring)
  rw [← mul_assoc] at he
  apply quiet_of_zero
  by_contra hn
  have hl := ENNReal.mul_lt_mul_left hn (D.finite_messages hw hc hν h) hs
  rw [one_mul] at hl
  exact hl.not_ge he

theorem still (hc : 0 < c) (hν : D.offspring ≠ ∞)
    (hs : D.offspring * ENNReal.ofReal (ResponseBound.rate c w) < 1) :
    (D.activity hw).limitTree.bethe c = (D.activity hw).limitTree.B₀ c := by
  obtain ⟨ξ,he,hv,_⟩ := (D.activity hw).maximizing_law hc
  rw [D.only_quiet hw hc hν hs he,D.quiet_value hw hc] at hv
  exact (add_right_cancel hv).symm

end
end Bethe.GW.Data
