module
public import OddSpin.RootLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Kernel.Representation

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section



/-! # Realizing random directing measures by two independent seeds -/

open ProbabilityTheory Topology

abbrev Val := Icc (-1:ℝ) 1
abbrev Child := ProbabilityMeasure Val
scoped instance (priority := high) : MeasurableSpace Child := borel Child
scoped instance (priority := high) : BorelSpace Child := ⟨rfl⟩
abbrev Directing := ProbabilityMeasure Child

lemma meas_child : Measurable (fun y : Child => y.toMeasure) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    ((BorelSpace.measurable_eq (α := Val)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed ?_ ?_ ?_ ?_
  · simp
  · intro s hs
    apply UpperSemicontinuous.measurable
    rw [upperSemicontinuous_iff_limsup_le]
    intro y
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_id (x := 𝓝 y)) hs
  · intro s hs h
    simp_rw [measure_compl hs (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub h
  · intro f hd hm h
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum h

def seedKernel : Kernel Child Val :=
  ⟨_,meas_child⟩

instance : IsMarkovKernel seedKernel := ⟨fun y => y.prop⟩
instance val_ne : Nonempty Val := ⟨⟨0, by constructor <;> norm_num⟩⟩

def draw := seedKernel.exists_measurable_map_eq_unitInterval.choose

theorem draw_meas : Measurable (Function.uncurry draw) :=
  seedKernel.exists_measurable_map_eq_unitInterval.choose_spec.1

theorem draw_law (y : Child) : Measure.map (draw y) volume = y.toMeasure :=
  seedKernel.exists_measurable_map_eq_unitInterval.choose_spec.2 y

def generate (z : Directing) : OneStep.Base Child unitInterval where
  outer := z.toMeasure
  inner := volume
  spin y u := draw y u
  meas := measurable_subtype_coe.comp draw_meas
  bound y u := abs_le.mpr (draw y u).prop

def scalar (n : ℕ) (y : Child) := ∫ v, (v.val:ℝ)^n ∂y.toMeasure

lemma scalar_cont (n : ℕ) : Continuous (scalar n) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun v : Val => v.val^n, by fun_prop⟩ : C(Val,ℝ))

lemma scalar_le (n : ℕ) (y : Child) : |scalar n y| ≤ 1 := by
  rw [scalar,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr v.prop)

lemma generate_mom (z : Directing) (n : ℕ) (y : Child) :
    OneStep.mom (generate z) n y = scalar (2*n) y := by
  have hm : Measurable (draw y) := draw_meas.comp (measurable_const.prodMk measurable_id)
  unfold scalar
  rw [← draw_law,integral_map hm.aemeasurable (by fun_prop)]
  rfl

theorem directing_seq (z : ℕ → Directing) :
    ∃ (z₀ : Directing) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z₀) :=
  CompactSpace.tendsto_subseq z


end
end OddSpin.Tree
