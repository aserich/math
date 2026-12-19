-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PressureRows

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p l L N : ℕ} [NeZero N] {F : Table κ p}

private lemma abs_law {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {μ : Measure A} [IsFiniteMeasure μ] {g : A → ℝ} {D : ℝ} (h : ∀ a, |g a| ≤ D) :
    Integrable g μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable D
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact h a)

lemma count_step (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r : ℝ≥0) (l : ℕ) :
    |rootCount N F u r (l+1) - rootCount N F u r l| ≤ 1 := by
  let μ := (weights L).prod (finiteUniform (Fin N))
  let ν := rootLaw l (fun _ => μ)
  let f := fun l (w : RootPath (Place L N) l) => averagedFree (located u (rootArray l w)) F r
  have hh (l w) : |f l w| ≤ |graphMean F r N| + l := average_row _ _ _ _ _
  have hi : Integrable (f (l+1)) (μ.prod ν) := abs_law (hh (l+1))
  have hg : Integrable (f l) ν := abs_law (hh l)
  change |(∫ z, f (l+1) z ∂μ.prod ν) - ∫ w, f l w ∂ν| ≤ 1
  have he := integral_fun_snd (μ := μ) (ν := ν) (f l)
  rw [probReal_univ,one_smul] at he
  rw [← he,← integral_sub hi (hg.comp_snd μ)]
  exact abs_integral_le_bound_ae _ (ae_of_all _ fun z => row_step u (rootArray l z.2) z.1 F r)

lemma total_rate (N : ℕ) [NeZero N] (F : Table κ p) (u : Kind L → ℝ) (r s t : ℝ≥0) (h : s ≤ t) :
    |total N F u r t - total N F u r s| ≤ (t:ℝ)-s := by
  have hh := poisson_average_rate_add s (t-s) (by norm_num : (0:ℝ) ≤ 1) (count_step N F u r)
  rw [add_tsub_cancel_of_le h,one_mul,NNReal.coe_sub h,← total_arrays,← total_arrays] at hh
  exact hh

lemma count_move (F : Table κ p) (u : Kind L → ℝ) (r : ℝ≥0) (l : ℕ) :
    |rootCount (N+1) F u r l - shiftCount N F u r l| ≤ 2*((l:ℝ)/(N+1)) := by
  let f := fun z : (Fin l → Kind L) × (Fin l → Fin (N+1)) => averagedFree (row u z.1 z.2) F r
  let g := fun z : (Fin l → Kind L) × (Fin l → Fin N) => averagedFree (row u z.1 z.2).lift F r
  let B := |graphMean F r (N+1)| + l
  have hf (z) : |f z| ≤ B := average_row _ _ _ _ _
  have hg (z) : |g z| ≤ B := average_row u z.1 (fun i => (z.2 i).succ) F r
  have h₁ := integral_root_prod_finite (weights L) l f (measurable_of_countable _) hf
  have h₂ := integral_root_prod_finite (weights L) l g (measurable_of_countable _) hg
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (·-·) h₁ h₂))) ?_
  have hi := abs_law (μ := Measure.pi (fun _ : Fin l => weights L))
    (g := fun a => FiniteLaw.uniform.expect (fun t => f (a,t))) (D := B)
    (fun a => FiniteLaw.abs_expect_le _ fun t => hf _)
  have hj := abs_law (μ := Measure.pi (fun _ : Fin l => weights L))
    (g := fun a => FiniteLaw.uniform.expect (fun t => g (a,t))) (D := B)
    (fun a => FiniteLaw.abs_expect_le _ fun t => hg _)
  rw [← integral_sub hi hj]
  exact abs_integral_le_bound_ae _ (ae_of_all _ fun a => mean_reroute u a F r)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
