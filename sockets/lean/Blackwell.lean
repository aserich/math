import BMSOrder
import Garbling
open MeasureTheory ProbabilityTheory Finset Filter Real Selection Sockets
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y Z : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
    (V : X → Measure Z) [∀ x, IsProbabilityMeasure (V x)]
    (D : Kernel Y Z) [IsMarkovKernel D]

theorem projected [DecidableEq X] (hd : After K V D) (n : ℕ) :
    Finer (finiteObs V n) (full K) := by
  intro f hf
  let ρ := fun c => piece D (mix K) (cell V n c)
  have hl (c) : ρ c ≤ mix K := piece_le D _ _
  have hi (c) : Integrable (fun y => f (likelihood K y)) (ρ c) :=
    (integrable_test K hf.ct).mono_measure (hl c)
  rw [full_eval K hf.ct]
  conv_rhs => arg 1; rw [← partition_pieces V D (mix K) n]
  rw [integral_finsetSum_measure (fun c _ => hi c)]
  apply sum_le_sum
  intro c _
  let s := cell V n c
  have hs : MeasurableSet s := cell_meas V n c
  have hu : ρ c Set.univ = mix V s := by
    rw [mix_after K V D hd hs]
    exact (withDensity_apply _ MeasurableSet.univ).trans (setLIntegral_univ _)
  have hr : (ρ c).real Set.univ = (mix V).real s := congrArg ENNReal.toReal hu
  change (mix V).real s * f (average V n c) ≤ ∫ y, f (likelihood K y) ∂ρ c
  rw [← hr]
  by_cases hz : ρ c = 0
  · simp [hz]
  let : NeZero (ρ c) := ⟨hz⟩
  let : IsFiniteMeasure (ρ c) := ⟨hu.trans_lt (measure_lt_top _ _)⟩
  have ht := (int_vector K).mono_measure (hl c)
  have he : average V n c = (⨍ y, likelihood K y ∂ρ c) := by
    rw [average_eq,hr]
    funext i
    have hg : (∫ y, likelihood K y ∂ρ c) i = (V i).real s :=
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : X => ℝ) i).integral_comp_comm ht).symm.trans
        (bary_piece K V D hd hs i)
    simp only [Pi.smul_apply,smul_eq_mul,hg]
    exact div_eq_inv_mul _ _
  have hb : ∀ᵐ y ∂ρ c, likelihood K y ∈ Set.Ici 0 :=
    ((bounded K).mono fun _ hy => box_nn hy).filter_mono (ae_mono (hl c))
  have hg := hf.cv.map_average_le hf.ct.continuousOn isClosed_Ici hb ht (hi c)
  rw [← he,average_eq,smul_eq_mul,← div_eq_inv_mul] at hg
  rw [mul_comm]
  exact (le_div_iff₀ (by exact measureReal_univ_pos)).mp hg

theorem blackwell (hd : After K V D) : Finer (full V) (full K) := by
  classical
  intro f hf
  by_contra! h
  obtain ⟨n,hn⟩ := (compare_test V (b:=1) le_rfl hf.ct (half_pos (sub_pos.mpr h))).exists
  have hh := hn skipObs (skip_chan le_rfl)
  rw [together_skip,together_skip] at hh
  linarith [(abs_le.mp hh).1,projected K V D hd n _ hf]

theorem noise_monotone {d m k : ℕ} [NeZero k] [NeZero d] (v : Fin k → Fin d) (w : Fin k → Fin m)
    {I : Type} [Preorder I] {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (L : ∀ i, Fin d → Bool → Measure (Ω i)) [∀ i j x, IsProbabilityMeasure (L i j x)]
    (hs : ∀ i j, Sym (L i j))
    (h : ∀ i j, i ≤ j → ∀ u, ∃ D : Kernel (Ω i) (Ω j), IsMarkovKernel D ∧ After (L i u) (L j u) D) :
    Monotone (fun i => Coding.optimum v w (L i)) := by
  apply Coding.ordered_noise v w L hs
  intro i j hij u
  obtain ⟨D,hD,ha⟩ := h i j hij u
  exact blackwell _ _ D ha
end Codes.Channel
