import Cells
open MeasureTheory ProbabilityTheory Finset Filter Real Selection
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
def gain (p : Selection.Dist X) (u : X → ℝ) :=
  p.E (fun i => phi (u i)) - phi (p.E u)

omit [Nonempty X] in
theorem mean_dist (p : Selection.Dist X) {u v : X → ℝ} {a : ℝ} (h : ∀ i, |u i - v i| ≤ a) :
    |p.E u - p.E v| ≤ a := by
  rw [← p.sub,abs_le]
  exact p.bounds (fun i => abs_le.mp (h i))

variable [DecidableEq X]
theorem uniform_gain {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ y ∂mix K, ∀ p : Selection.Dist X,
      |gain p (likelihood K y) - gain p (average K n (code n (likelihood K y)))| ≤ ε := by
  obtain ⟨δ,hd,hφ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (phi_ct.continuousOn : ContinuousOn phi (Set.Icc (0:ℝ) (Fintype.card X)))) (ε/2)
        (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hd),eventually_gt_atTop 0] with n hn hn'
  filter_upwards [bounded K,means_close K hn'] with y hy hw
  intro p
  let u := likelihood K y
  let w := average K n (code n u)
  have hh (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) (Fintype.card X)) (hb : b ∈ Set.Icc (0:ℝ) (Fintype.card X))
      (hs : |a - b| ≤ (n:ℝ)⁻¹) : |phi a - phi b| ≤ ε/2 := by
    rw [← Real.dist_eq] at hs ⊢
    exact (hφ a ha b hb (hs.trans_lt hn)).le
  have hp := mean_dist p (u:=fun i => phi (u i)) (v:=fun i => phi (w i))
    (fun i => hh _ _ (hy i) (hw.1 i) (hw.2 i))
  have hq := hh _ _ (p.bounds hy) (p.bounds hw.1) (mean_dist p hw.2)
  change |gain p u - gain p w| ≤ ε
  change |phi (p.E u) - phi (p.E w)| ≤ ε/2 at hq
  unfold gain
  rw [abs_le] at *
  constructor <;> linarith
end Codes.Channel
