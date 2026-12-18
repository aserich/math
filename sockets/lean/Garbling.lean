import Tests
open MeasureTheory ProbabilityTheory Finset Filter Real Selection Sockets
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y Z : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
    (V : X → Measure Z) [∀ x, IsProbabilityMeasure (V x)]
    (D : Kernel Y Z) [IsMarkovKernel D]

def After := ∀ i s, MeasurableSet s → V i s = ∫⁻ y, D y s ∂K i

omit [Nonempty X] [∀ x, IsProbabilityMeasure (K x)] [∀ x, IsProbabilityMeasure (V x)] [IsMarkovKernel D] in
theorem mix_after (hd : After K V D) {s : Set Z} (hs : MeasurableSet s) :
    mix V s = ∫⁻ y, D y s ∂mix K := by
  rw [mix,mix,smul_apply,lintegral_smul_measure,sum_apply,lintegral_finsetSum_measure]
  simp_rw [fun i => hd i s hs]

def piece (μ : Measure Y) (s : Set Z) := μ.withDensity (fun y => D y s)

omit [∀ x, IsProbabilityMeasure (K x)] [Nonempty X] in
theorem piece_le (μ : Measure Y) (s : Set Z) : piece D μ s ≤ μ := by
  refine Measure.le_intro fun t ht _ => ?_
  rw [piece,withDensity_apply _ ht]
  calc
    _ ≤ ∫⁻ _ in t, (1:ℝ≥0∞) ∂μ := lintegral_mono fun _ => prob_le_one
    _ = _ := by simp

omit [∀ x, IsProbabilityMeasure (V x)] in
theorem bary_piece (hd : After K V D) {s : Set Z} (hs : MeasurableSet s) (i : X) :
    (∫ y, likelihood K y i ∂piece D (mix K) s) = (V i).real s := by
  rw [piece,integral_withDensity_eq_integral_toReal_smul (D.measurable_coe hs)
    (Eventually.of_forall fun _ => measure_lt_top _ _), Measure.real_def, hd i s hs]
  simp only [smul_eq_mul,likelihood]
  simp_rw [mul_comm]
  change (∫ y, ((K i).rnDeriv (mix K) y).toReal • (D y s).toReal ∂mix K) = _
  rw [integral_rnDeriv_smul (ac K i),integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (D.measurable_coe hs).ennreal_toReal.aestronglyMeasurable]
  simp

variable [DecidableEq X]
omit [Nonempty X] [∀ x, IsProbabilityMeasure (V x)] in
theorem partition_pieces (μ : Measure Y) (n : ℕ) :
    ∑ c, piece D μ (cell V n c) = μ := by
  ext s hs
  rw [sum_apply]
  simp_rw [piece,withDensity_apply _ hs]
  rw [← lintegral_finsetSum]
  · have hh (y : Y) : ∑ c, D y (cell V n c) = 1 := by
      have hu : (⋃ c, cell V n c) = Set.univ := by ext; simp [cell]
      have hdis : Pairwise (Function.onFun Disjoint (cell V n)) :=
        fun _ _ h => Set.disjoint_left.mpr fun _ hc he => h (Eq.trans (Eq.symm hc) he)
      have he := measure_iUnion (μ:=D y) hdis (cell_meas V n)
      rw [hu,measure_univ,tsum_fintype] at he
      exact he.symm
    simp_rw [hh]
    simp
  · exact fun i _ => D.measurable_coe (cell_meas V n i)

end Codes.Channel
