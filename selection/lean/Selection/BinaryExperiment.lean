module
public import Selection.ProposalLimit
public import Selection.BinaryStationarity

/-! The mean-coordinate form of the binary observation experiment. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology Sparse.Process
open scoped ENNReal
noncomputable section
namespace Sparse.Binary
abbrev Interval := ↥(Set.Icc (-1:ℝ) 1)
variable {ξ : Measure Interval} {c δ b u : ℝ} {a : Eval ℝ}

def fromMean (z : Interval) : Law :=
  ⟨fun i => (1 + spin i * z.val)/2,by
    intro i
    cases i <;> norm_num [spin] <;> linarith [z.property.1,z.property.2],
   by simp [spin];ring⟩

theorem fromMean_ct : Continuous fromMean := by
  apply Continuous.subtype_mk
  apply continuous_pi
  exact fun _ => (continuous_const.add (continuous_const.mul
    continuous_subtype_val)).div_const _

@[simp] theorem fromMean_eq (z : Interval) : mean (fromMean z) = z.val := by
  change (1 + spin true * z.val)/2 - (1 + spin false * z.val)/2 = _
  simp [spin]
  ring

@[simp] theorem fromMean_inv (p : Law) : fromMean ⟨mean p,abs_le.mp (range_mean p)⟩ = p := by
  refine Selection.Dist.ext fun i => ?_
  change (1 + spin i * mean p) / 2 = p i
  cases i <;> norm_num [spin,mean] <;> linarith [one p]

theorem mean_continuous : Continuous mean :=
  (Selection.Dist.continuous_apply true).sub (Selection.Dist.continuous_apply false)

theorem scalar_bary (p : Law) (μ : Trial Bool) :
    Bary p μ ↔ image μ id = mean p := by
  change Bary p μ ↔ av μ (fun x => x true - x false) = p true - p false
  rw [av_sub μ (Selection.Dist.continuous_apply true) (Selection.Dist.continuous_apply false)]
  constructor
  · intro h; rw [h,h]
  intro h i
  have hc : av μ (fun x => x true) + av μ (fun x => x false) = 1 := by
    rw [← av_add μ (Selection.Dist.continuous_apply true) (Selection.Dist.continuous_apply false)]
    simp_rw [one,av_const]
  cases i <;> linarith [one p]

theorem represent [IsFiniteMeasure ξ] :
    ∃ a : Eval ℝ, Regular a ∧ ∀ g, Continuous g → a g = ∫ z, g z.val ∂ξ := by
  by_cases hz : ξ Set.univ = 0
  · exact ⟨0,zero_reg,fun g _ => by simp [Measure.measure_univ_eq_zero.mp hz]⟩
  let η := (ξ Set.univ)⁻¹ • ξ
  have hi : IsProbabilityMeasure η :=
    ⟨by simp [η,ENNReal.inv_mul_cancel hz (measure_ne_top ξ _)]⟩
  let μ : Trial Bool := ⟨η.map fromMean,(Measure.isProbabilityMeasure_map_iff
    fromMean_ct.measurable.aemeasurable).mpr hi⟩
  refine ⟨ξ.real Set.univ • image μ,
    ((av_reg μ).push_map mean_continuous).scale _, fun g hg => ?_⟩
  change ξ.real Set.univ * (∫ p, (g ∘ mean) p ∂η.map fromMean) = _
  rw [integral_map fromMean_ct.measurable.aemeasurable
    (hg.comp mean_continuous).aestronglyMeasurable]
  simp only [Function.comp_apply,fromMean_eq,η,integral_smul_measure,smul_eq_mul,
    Measure.real_def,ENNReal.toReal_inv,← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hz,measure_ne_top ξ _⟩),one_mul]

def cap (c δ : ℝ) := c + |δ| + 1
theorem mark_ct (c δ : ℝ) : Continuous (mark c δ) :=
  continuous_pi fun _ => continuous_const.add (continuous_const.mul continuous_id)
theorem bound (h : |δ| < c) (i : Bool) {z : ℝ} (hz : |z| ≤ 1) :
    mark c δ z i ∈ Set.Icc 0 (cap c δ) := by
  have hu : |δ * spin i * z| ≤ |δ| := by
    have hs : |spin i| = 1 := by cases i <;> norm_num [spin]
    rw [abs_mul,abs_mul,hs,mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  obtain ⟨ha,hb⟩ := abs_le.mp hu
  unfold mark cap
  constructor <;> linarith
theorem link_range (h : |δ| < c) (i : Fin 2 → Bool) :
    link c δ i ∈ Set.Icc 0 (cap c δ) :=
  bound h (i 0) (z:=spin (i 1)) (by cases i 1 <;> norm_num [spin])

theorem mark_valid (h : |δ| < c) (ha : Regular a)
    (he : ∀ g, Continuous g → a g = ∫ z, g z.val ∂ξ) :
    Valid (push a (mark c δ)) (cap c δ) ∧
    Realizes ξ (fun z => mark c δ z.val) (push a (mark c δ)) := by
  have hf (f : (Bool → ℝ) → ℝ) (hc : Continuous f) :
      push a (mark c δ) f = ∫ z, f (mark c δ z.val) ∂ξ :=
    he (f ∘ mark c δ) (hc.comp (mark_ct _ _))
  have hr (z : Interval) : mark c δ z.val ∈ box Bool 0 (cap c δ) :=
    fun i => bound h i (abs_le.mpr z.property)
  refine ⟨⟨ha.push_map (mark_ct _ _),by unfold cap; linarith [abs_nonneg δ],?_⟩,
    ⟨(mark_ct _ _).comp continuous_subtype_val,fun x => box_nn (hr x),hf⟩⟩
  intro f hc hp
  rw [hf f hc]
  exact integral_nonneg fun z => hp _ (hr z)

end Sparse.Binary
