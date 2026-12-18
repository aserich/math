module
public import Bethe.PaperTree
public import Bethe.WordThreshold

@[expose] public section
namespace Bethe.Paper
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W t : ℝ}


open Net.Bond

variable (hc : 0 < c) (L : Net.Law c W)

/-- Corollary 9 with the radius-zero rule itself. Its open edges are
those of independent percolation (Direct.independent_open). -/
theorem percolation (hf : L.FiniteMean) (hb : L.Zero) :
    Direct.V (Direct.independent hc) L =
      ((base L + log (1+c)/2 *
        (∫ v, max ((count (trim v.1.1 v.2) v.1.2:ℝ)-2) 0 ∂experiment L) : ℝ) : EReal) ∧
    Direct.V (Direct.independent hc) L ≤ B hc L.μ ∧
    (0 < (experiment L).real {v | Infinite (Cluster v)} →
      (base L:EReal) < Direct.V (Direct.independent hc) L) ∧
    (c < 1 → (B hc L.μ = (base L:EReal) ↔
      (experiment L).real {v | Infinite (Cluster v)} = 0)) := by
  rw [Direct.independent_score hc hf hb,B_eq]
  exact ⟨congrArg (fun x : ℝ => (x:EReal)) (identity L hc hf),bound L hc hf hb,
    fun h => EReal.coe_lt_coe_iff.mpr (strict L hc hf h),iff_zero L hc hf hb⟩

variable {w : ℝ} (D : GW.Data W) [D.Positive] (hz : ∀ᵐ s ∂D.sites, s.2.val = 0)
  (hu : ∀ᵐ e ∂D.weights, e.val = w)
include hz hu

/-- Corollary 9a. The product is in the extended nonnegative reals.
In particular, at zero activity the convention is zero times infinity
equals zero. No finite second moment is assumed. -/
theorem threshold (h₁ : c < 1) (hw : 0 ≤ w) :
    (B hc (D.rooted hc).μ = (base (D.rooted hc):EReal) ↔
      ENNReal.ofReal (w/(1+c+w)) *
        ((∫⁻ s, (s.1:ℝ≥0∞)*(↑(s.1-1)) ∂D.sites) / ENNReal.ofReal D.mean) ≤ 1) ∧
    (0 < w → (∫⁻ s, (s.1:ℝ≥0∞)^2 ∂D.sites) = ∞ →
      (base (D.rooted hc):EReal) < B hc (D.rooted hc).μ) := by
  rw [B_eq]
  exact ⟨(D.ordinary_threshold hc hz hu h₁ hw).1,D.ordinary_heavy_tail hc hz hu⟩

end
end Bethe.Paper
