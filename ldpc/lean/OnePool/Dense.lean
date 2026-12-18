module
public import OnePool.Lower
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {S Q Y : Type} {k n N : ℕ} {a b c ε δ h : ℝ}
  {tag : Fin k → Y} {A : Sheet Q k n} {D : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k}

variable [Fintype Q]

theorem finite_support (μ : Trial Q) (t : Finset (Selection.Dist Q))
    (ht : ∀ᵐ p ∂(μ : Measure (Selection.Dist Q)), p ∈ (t : Set (Selection.Dist Q))) :
    Atomic (av μ) := by
  let w := fun p => (μ : Measure (Selection.Dist Q)).real {p}
  have eq (f : Selection.Dist Q → ℝ) : av μ f = ∑ p : ↥t, w p * f p := by
    have hu := setIntegral_finset t (IntegrableOn.finset (f := f)
      (μ := (μ : Measure (Selection.Dist Q))) (s := t))
    rw [Measure.restrict_eq_self_of_ae_mem ht] at hu
    exact hu.trans (sum_coe_sort t (fun p => w p * f p)).symm
  have he := eq fun _ => 1
  simp only [av_const,mul_one] at he
  exact ⟨↥t,_,⟨fun p => w p,fun _ => measureReal_nonneg,he.symm⟩,
    Subtype.val,funext eq⟩

theorem finite_map (μ : Trial Q) (s : SimpleFunc (Selection.Dist Q) (Selection.Dist Q)) :
    Atomic (av (μ.map s)) := by
  apply finite_support _ s.range
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff s.measurable.aemeasurable s.range.finite_toSet.measurableSet).mpr
  exact ae_of_all _ fun x => s.mem_range_self x

variable [Nonempty Q]

def quantize (n : ℕ) : SimpleFunc (Selection.Dist Q) (Selection.Dist Q) :=
  SimpleFunc.approxOn id measurable_id Set.univ (Selection.Dist.uniform Q) trivial n

theorem refine_grid (μ : Trial Q) :
    Tendsto (fun n => μ.map (quantize n)) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable (quantize _).measurable f.continuous.stronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (quantize n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm _) ?_
  refine ae_of_all _ fun x => f.continuous.continuousAt.tendsto.comp ?_
  exact SimpleFunc.tendsto_approxOn (f := id) measurable_id
    (Set.mem_univ (Selection.Dist.uniform Q)) (subset_closure (Set.mem_univ x))


end
end OnePool
