import Coding
open Selection Sockets Finset Filter Topology MeasureTheory OnePool Real
noncomputable section
namespace Codes.MET
variable {Y : Type} [DecidableEq Y] {k d m n : ℕ} {a b : ℝ}

open Codes.Channel
attribute [local instance] mix_unit


/-- Relabeling the output transfers the *entire* law of its likelihood vector. -/
theorem symmetric_full {Z : Type} [MeasurableSpace Z]
    (K : Bool → Measure Z) [∀ x, IsProbabilityMeasure (K x)] (hs : Sym K) :
    Invariant complement (Codes.Channel.full K) := by
  obtain ⟨T,ht⟩ := hs
  have hm : (mix K).map T = mix K := by
    rw [mix,Measure.map_smul _ T.measurable.aemeasurable,Fintype.sum_bool,
      Measure.map_add _ _ T.measurable,ht,ht]
    simp [add_comm]
  have h : ∀ᵐ y ∂mix K, ∀ i, likelihood K (T y) i = likelihood K y (!i) := by
    apply ae_all_iff.mpr
    intro i
    have he := T.measurableEmbedding.rnDeriv_map (K (!i)) (mix K)
    rw [ht,hm,Bool.not_not] at he
    exact he.mono fun _ hy => congrArg ENNReal.toReal hy
  let R : Bias ≃ᵐ Bias :=
    { toFun := permute flip
      invFun := permute flip
      left_inv := fun p => Selection.Dist.ext fun i => by cases i <;> rfl
      right_inv := fun p => Selection.Dist.ext fun i => by cases i <;> rfl
      measurable_toFun := (permute_ct _).measurable
      measurable_invFun := (permute_ct _).measurable }
  have he : (law K : Measure Bias).map R = (law K : Measure Bias) := by
    change ((mix K).map (pointLaw K)).map R = (mix K).map (pointLaw K)
    rw [Measure.map_map R.measurable (measurable_point _)]
    refine Eq.trans (b := (mix K).map (pointLaw K ∘ T)) ?_ ?_
    · apply Measure.map_congr
      filter_upwards [h,normalized K] with y hy hn
      have hh : ∑ i, likelihood K (T y) i = (Fintype.card Bool:ℝ) := by
        simpa [Fintype.sum_bool,hy,add_comm] using hn
      refine Selection.Dist.ext fun i => ?_
      change coordinates K y (!i) = coordinates K (T y) i
      simp only [coordinates,hn,hh,ite_true]
      rw [hy]
    rw [← Measure.map_map (measurable_point _) T.measurable,hm]
  intro f
  exact (integral_map_equiv (μ:= (law K : Measure Bias)) R (f ∘ expand)).symm.trans
    (congrArg (fun μ : Measure Bias => ∫ p, (f ∘ expand) p ∂μ) he)
end Codes.MET
