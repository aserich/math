import Selection.BinaryExperiment
import SideLimit

open Selection MeasureTheory Filter Topology
open Sparse.Process Sparse.Proposals
noncomputable section
namespace Sparse.Binary

/-- The expected Hamiltonian with all proposals, including rejected ones.
The side proposal intensity at each site is n ξ, and there are u choose(n,2)
graph proposals in expectation (see Proposals.graph_intensity). -/
def enriched (p : Law) (c δ u : ℝ) (ξ : Measure Interval) :=
  hamiltonian p (link c δ) (u/2) ξ (fun z => mark c δ z.val)

/-- Pointwise convergence and selection in mean coordinates, in either
sign of the contrast, also when the time or the side measure is zero. -/
theorem enriched_limit {c δ u : ℝ} (p : Law) (ξ : Measure Interval) [IsFiniteMeasure ξ]
    (hd : |δ| < c) (hu : 0 ≤ u) :
    ∃ (a : Eval ℝ) (μ : Trial Bool), Regular a ∧
      (∀ g, Continuous g → a g = ∫ z, g z.val ∂ξ) ∧ image μ id = mean p ∧
      gamma p c δ u a (image μ) = image μ ∧
      Tendsto (enriched p c δ u ξ) atTop (𝓝 (potential p c δ u a (image μ))) ∧
      ∀ ν, gamma p c δ u a (image ν) = image ν →
        potential p c δ u a (image ν) ≤ potential p c δ u a (image μ) := by
  obtain ⟨a,ha,he⟩ := represent (ξ:=ξ)
  obtain ⟨hl,hr⟩ := mark_valid hd ha he
  have hw := link_range hd
  have ht : 0 ≤ u/2 := by positivity
  obtain ⟨m,⟨μ,hμ,hval,hmax⟩,hlim⟩ := Side.exposure hl hw (by decide) p ht
  have hm := response_bary hl hw ht p μ
  rw [hμ] at hm
  refine ⟨a,μ,ha,he,(scalar_bary p μ).mp hm,(fixed_iff p c δ u a μ).mp hμ,?_,?_⟩
  · have hz := hamiltonian_limit hr hl
      (fun z i => bound hd i (abs_le.mpr z.property)) hw ht p hlim
    rw [mass_push] at hz
    rw [normalization p μ a hl hw hu] at hval
    rw [show potential p c δ u a (image μ) = m - (u/2 + mass a) by linarith]
    exact hz
  · intro ν hn
    have h := hmax ν ((fixed_iff p c δ u a ν).mpr hn)
    rw [normalization p ν a hl hw hu] at h
    rw [normalization p μ a hl hw hu] at hval
    linarith
end Sparse.Binary
