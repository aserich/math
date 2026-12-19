module
public import Occupy.LawStatement
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

/-- Coordinate zero is the first allowed length, h + 1. -/
abbrev Paths := ℕ → ℕ
def takeFirst (L : ℕ) (ω : Paths) (i : Fin L) := ω i.val

theorem takeFirst_meas (L : ℕ) : Measurable (takeFirst L) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

def HasCounts (μ : Measure Paths) (d k h : ℕ) : Prop :=
  ∀ (L : ℕ) (x : Fin L → ℕ), μ.real {ω | takeFirst L ω = x} = independent (means d k h L) x

def countLaw (a : ℝ) : Measure ℕ :=
  Measure.sum (fun i : ℕ => ENNReal.ofReal (poisson (max a 0) i) • Measure.dirac i)

theorem countLaw_prob (a : ℝ) : IsProbabilityMeasure (countLaw a) := by
  have hn := poisson_nn (le_max_right a 0)
  have he : HasSum (poisson (max a 0)) 1 := by simpa using poisson_test (max a 0) 1
  constructor
  rw [countLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn he.summable,he.tsum_eq,ENNReal.ofReal_one]

theorem countLaw_single {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    (countLaw a {j}).toReal = poisson a j := by
  rw [countLaw,Measure.sum_smul_dirac_singleton,max_eq_left ha,ENNReal.toReal_ofReal (poisson_nn ha j)]

theorem exists_process (hd : 2 ≤ d) (hk : 3 ≤ k) (h : ℕ) :
    ∃ μ : Measure Paths, IsProbabilityMeasure μ ∧ HasCounts μ d k h := by
  let m := fun i : ℕ => countLaw (intensity d k 1 (h+i+1))
  let : ∀ i, IsProbabilityMeasure (m i) := fun i => countLaw_prob _
  refine ⟨Measure.infinitePi (X:=fun _ : ℕ => ℕ) m, inferInstance, ?_⟩
  intro L x
  let g (i : ℕ) := if hi : i < L then x ⟨i,hi⟩ else 0
  have eq : {ω | takeFirst L ω = x} =
      (↑(range L) : Set ℕ).pi (fun i => {g i} : ℕ → Set ℕ) := by
    ext ω
    rw [Set.mem_ofPred,Set.mem_pi]
    constructor
    · intro he i hi
      have hv := mem_range.mp hi
      change ω i = g i
      rw [show g i = x ⟨i,hv⟩ from by simp [g,hv]]
      exact congrFun he ⟨i,hv⟩
    · intro he
      funext i
      exact (show ω i.val = g i.val from he i.val (mem_range.mpr i.isLt)).trans (dite_eq_left i.isLt)
  rw [Measure.real_def,eq,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _),
    ENNReal.toReal_prod,Finset.prod_range,independent]
  refine prod_congr rfl fun i _ => ?_
  unfold m g
  rw [dite_eq_left i.isLt, countLaw_single (intensity_nn hd hk _)]
  rfl

end
end Occupy.Product
