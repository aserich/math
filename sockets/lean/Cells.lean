import Likelihood
open MeasureTheory ProbabilityTheory Finset Filter Real Selection
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
open scoped Classical
def cell (n : ℕ) (c : Cell X n) := {y | code n (likelihood K y) = c}
omit [Nonempty X] [∀ x, IsProbabilityMeasure (K x)] in
theorem cell_meas (n : ℕ) (c : Cell X n) : MeasurableSet (cell K n c) :=
  ((code_meas n).comp (measurable_likelihood K)) (measurableSet_singleton c)

variable [DecidableEq X]
def bins (n : ℕ) (μ : Measure Y) [IsProbabilityMeasure μ] : Selection.Dist (Cell X n) := by
  refine ⟨fun c => μ.real (cell K n c),fun _ => measureReal_nonneg,?_⟩
  have hd : (↑(univ : Finset (Cell X n)) : Set _).PairwiseDisjoint (cell K n) := by
    intro c _ d _ h
    exact Set.disjoint_left.mpr fun y hc hd => h (Eq.trans (Eq.symm hc) hd)
  rw [← measureReal_biUnion_finset hd (fun c _ => cell_meas K n c)]
  have he : (⋃ c ∈ univ, cell K n c) = Set.univ := by
    ext y
    simp [cell]
  rw [he,probReal_univ]

def quantized (n : ℕ) (x : X) := bins K n (K x)
def average (n : ℕ) (c : Cell X n) (x : X) :=
  quantized K n x c / bins K n (mix K) c

omit [DecidableEq X] in
theorem positive_cell (n : ℕ) :
    ∀ᵐ y ∂mix K, 0 < (mix K).real (cell K n (code n (likelihood K y))) := by
  have h : ∀ᵐ y ∂mix K, ∀ c : Cell X n, y ∈ cell K n c → 0 < (mix K).real (cell K n c) := by
    refine ae_all_iff.mpr fun c => ?_
    by_cases hz : mix K (cell K n c) = 0
    · have hnot : ∀ᵐ y ∂mix K, y ∉ cell K n c := ae_iff.mpr (by simpa using hz)
      exact hnot.mono fun _ hy hc => False.elim (hy hc)
    exact Eventually.of_forall fun _ _ => lt_of_le_of_ne measureReal_nonneg
      (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top (mix K) _)).mp hz))
  exact h.mono fun _ hy => hy _ rfl

theorem means_close {n : ℕ} (hn : 0 < n) :
    ∀ᵐ y ∂mix K, let w := average K n (code n (likelihood K y))
                 w ∈ box X 0 (Fintype.card X) ∧ ∀ x, |likelihood K y x - w x| ≤ (n:ℝ)⁻¹ := by
  filter_upwards [bounded K,positive_cell K n] with y hy hp
  let c := code n (likelihood K y)
  let s := cell K n c
  have h (x : X) (a b : ℝ)
      (h0 : ∀ z, likelihood K z ∈ box X 0 (Fintype.card X) → z ∈ s →
        likelihood K z x ∈ Set.Icc a b) : average K n c x ∈ Set.Icc a b := by
    have hh : ∀ᵐ z ∂(mix K).restrict s, likelihood K z x ∈ Set.Icc a b := by
      filter_upwards [ae_restrict_of_ae (bounded K),ae_restrict_mem (cell_meas K n c)] with z hz hs
      exact h0 z hz hs
    have hl := integral_mono_ae (integrable_const a) (int_lik K x).integrableOn (hh.mono fun _ hz => hz.1)
    have hu := integral_mono_ae (int_lik K x).integrableOn (integrable_const b) (hh.mono fun _ hz => hz.2)
    rw [setIntegral_const,smul_eq_mul,mass,mul_comm] at hl hu
    change a ≤ (K x).real s / (mix K).real s ∧ (K x).real s / (mix K).real s ≤ b
    exact ⟨(le_div_iff₀ hp).mpr hl,(div_le_iff₀ hp).mpr hu⟩
  refine ⟨fun i => h i _ _ (fun _ hz _ => hz i),fun x => ?_⟩
  have hb := h x (likelihood K y x - (n:ℝ)⁻¹) (likelihood K y x + (n:ℝ)⁻¹) (by
    intro z hz hs
    have he := abs_le.mp (same_cell hn hz hy hs x)
    constructor <;> linarith)
  change |likelihood K y x - average K n c x| ≤ _
  rw [abs_le]
  constructor <;> linarith [hb.1,hb.2]
end Codes.Channel
