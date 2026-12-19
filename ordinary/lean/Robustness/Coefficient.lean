module
public import Robustness.Rounding

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


def benchmark (ε : ℝ) := 2+ε-√(4+2*ε)

theorem half_margin {ε : ℝ} (he : 0 < ε) : ε/2 < benchmark ε := by
  have ht : √(4+2*ε) < 2+ε/2 := by
    exact (Real.sqrt_lt (by positivity) (by positivity)).mpr (by nlinarith [sq_pos_of_pos he])
  unfold benchmark
  linarith

def energyLevel (ε h : ℝ) := 2*(1-h)^2*(2+ε)

theorem choose_level {ε c : ℝ} (he : 0 < ε) (hc : c < benchmark ε) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ 4 < energyLevel ε h ∧
      c < energyLevel ε h/2 - (1+h)*√(energyLevel ε h) := by
  have ht : Continuous (energyLevel ε) := by unfold energyLevel; fun_prop
  let f := fun h => energyLevel ε h/2 - (1+h)*√(energyLevel ε h)
  have hf : Continuous f := by unfold f; fun_prop
  have ht' : 4 < energyLevel ε 0 := by unfold energyLevel; linarith
  have hf' : c < f 0 := by
    unfold f
    rw [show energyLevel ε 0 = 4+2*ε by unfold energyLevel;ring]
    unfold benchmark at hc
    linarith only [hc]
  have hr : ∀ᶠ h : ℝ in 𝓝[>] 0, c < f h := (hf.continuousWithinAt).eventually (lt_mem_nhds hf')
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, 4 < energyLevel ε h :=
    ht.continuousWithinAt.eventually (lt_mem_nhds ht')
  have hu : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  exact (hp.and (hu.and (hs.and hr))).exists

theorem coefficient {u c h L : ℝ} (hu : 0 < u) (hc : c < u/2 - (1+h)*√u) (hl : 0 ≤ L) :
    c * L ≤ u * L/2 - (1+h)*√(u*L*L) := by
  rw [mul_assoc, ← sq, Real.sqrt_mul hu.le,Real.sqrt_sq hl]
  linarith only [mul_le_mul_of_nonneg_right hc.le hl]


end
end RowLP.Stability
