module
public import Bethe.GWMoment

@[expose] public section
namespace Bethe.GW.Data
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} (D : Data W)

variable [D.Positive] {w : ℝ} (hc : 0 < c) (hw : 0 ≤ w)
    (hz : ∀ᵐ s ∂D.sites, s.2.val = 0)
    (hu : ∀ᵐ e ∂D.weights, e.val = w)

include hu in
theorem base :
    D.limitTree.B₀ c = log (1+c) + D.mean*baseBond c w / 2 := by
  let B := D.branches
  have he : ∀ᵐ v ∂B.vertices, ∀ i, B.tree.w v i = w := by
    refine ae_all_iff.mpr fun i => ?_
    have ht : MeasurePreserving (fun v : B.V => (v.2 i).1.1) B.vertices D.weights :=
      measurePreserving_fst.comp (measurePreserving_fst.comp
        ((single B.armLaw i).comp measurePreserving_snd))
    exact ht.quasiMeasurePreserving.ae hu
  have h : (∫ v, D.limitTree.star (fun v i => baseBond c (D.limitTree.w v i)) v ∂D.limitTree.μ) =
      D.mean*baseBond c w := by
    rw [← D.mean_degree,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [he] with v hv
    refine (sum_congr rfl fun i _ => congrArg (baseBond c) (hv i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [B₀,h]

/-- Extended-real reproduction number. In particular zero times an
infinite factorial moment is zero. -/
def multiplier (c w : ℝ) :=
  ENNReal.ofReal (theta c w) * (D.factorial / ENNReal.ofReal D.mean)

include hc hw in
theorem extinction :
    (D.branches.uniform hw).percolation hc = 0 ↔ D.multiplier c w ≤ 1 := by
  rw [D.branches.percolation_iff hw hc,D.reproduction (theta_unit hc hw).1]
  rfl

include hc hw hz hu

/-- Configuration-model threshold for 1 < q < 2. -/
theorem threshold (h₁ : c < 1) :
    D.limitTree.bethe c = D.limitTree.B₀ c ↔
      ENNReal.ofReal (w/(1+c+w)) * (D.factorial / ENNReal.ofReal D.mean) ≤ 1 := by
  have he : D.limitTree.Same (D.branches.uniform hw) := D.branches.uniform_same hw hz hu
  rw [he.bethe,D.base hu,← D.branches.uniform_base hw,
    percolation_test hc h₁ (D.branches.uniform_bounded hw) D.finite_mean (fun _ => rfl)]
  exact D.extinction hc hw

theorem above (h : 1 < D.multiplier c w) : D.limitTree.B₀ c < D.limitTree.bethe c := by
  have he : D.limitTree.Same (D.branches.uniform hw) := D.branches.uniform_same hw hz hu
  rw [he.bethe,D.base hu,← D.branches.uniform_base hw]
  exact bethe_of_percolation hc (D.branches.uniform_bounded hw) D.finite_mean
    (fun _ => rfl) (lt_of_le_of_ne measureReal_nonneg
      (fun he' => h.not_ge ((D.extinction hc hw).mp he'.symm)))

omit hw in
/-- Infinite second moment gives strict excess at every positive
activity. This implication in fact holds at every real q > 1. -/
theorem heavy_tail (hw' : 0 < w) (h : D.second = ∞) :
    D.limitTree.B₀ c < D.limitTree.bethe c := by
  refine D.above hc hw'.le hz hu ?_
  have hp : 0 < theta c w := div_pos hw' (by positivity)
  rw [multiplier,D.infinite h,ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  exact ENNReal.one_lt_top

omit hw hu in
theorem zero_activity (h₁ : c < 1) (h₀ : ∀ᵐ e ∂D.weights, e.val = 0) :
    D.limitTree.bethe c = D.limitTree.B₀ c := by
  apply (D.threshold hc le_rfl hz h₀ h₁).mpr
  simp

end
end Bethe.GW.Data
