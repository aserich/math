module
public import Bethe.SiteDeviation
public import Bethe.ConfigurationRDE

@[expose] public section
namespace Bethe.CM.Empirical
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

variable {C : ℕ → Config} {W c : ℝ} {D : Data W} (h : Empirical C D)
    (K : Fields D) (hc : 0 < c)
include h hc

theorem deviations :
    Tendsto (fun n => ∫ ω, |(C n).deviation K c ω| ∂(C n).law K) atTop (𝓝 0) := by
  refine of_square ?_
  simp only [sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop h.grows) (fun _ => sq_nonneg _) (fun n => (C n).dev_bound K hc)

/-- Theorem 8 at zero mean. No second-moment bound or restriction on
the degrees carrying a vanishing fraction of the vertices is required. -/
theorem zero_limit (hd : D.mean = 0) :
    InMean C K hc (emptyValue K c 0) ∧ InProbability C K hc (emptyValue K c 0) := by
  suffices hh : InMean C K hc (emptyValue K c 0) from ⟨hh,hh.prob⟩
  have he := (h.deviations K hc).add (h.means.mul_const (scale c W + W/2))
  rw [hd,zero_mul,zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
  intro n
  have hi := ((C n).dev_int K hc).abs
  have hh := integral_mono ((C n).error_int K hc (emptyValue K c 0))
    (hi.add (integrable_const ((C n).average * (scale c W + W/2)))) ((C n).pointwise K hc)
  simp only [Pi.add_apply,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul] at hh
  exact hh

end
end Bethe.CM.Empirical
