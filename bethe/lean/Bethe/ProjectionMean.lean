module
public import Bethe.ProjectionCost

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

variable {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {p : A → Dist X} {r : Dist X}


def Kernel (p : A → Dist X) := ∀ i, Measurable fun z => p z i

theorem Kernel.expect (hm : Kernel p) (f : X → ℝ) :
    Measurable fun z => (p z).E f :=
  Finset.measurable_sum _ fun i _ => (hm i).mul_const _

theorem Kernel.project (hm : Kernel p) (g : X → Y) : Kernel (fun z => (p z).image g) :=
  fun i => hm.expect (fun a => if g a = i then 1 else 0)

theorem Kernel.integ (hm : Kernel p) (ν : Measure A) [IsProbabilityMeasure ν] (i : X) :
    Integrable (fun z => p z i) ν :=
  int_bound (hm i) (fun z => (abs_of_nonneg ((p z).nn i)).trans_le ((p z).le i))

theorem Kernel.cost (hm : Kernel p) (ν : Measure A) [IsProbabilityMeasure ν] (f : X → ℝ) :
    Integrable (fun z => (p z).E f) ν :=
  integrable_finsetSum _ (fun i _ => (hm.integ ν i).mul_const _)

def Average (ν : Measure A) (p : A → Dist X) (r : Dist X) :=
  ∀ i, (∫ z, p z i ∂ν) = r i

theorem Average.ae (h : Average ν p r) (hm : Kernel p) : ∀ᵐ z ∂ν, Supported (p z) r := by
  apply ae_all_iff.mpr
  intro i
  rcases (r.nn i).eq_or_lt with he|he
  · have hh := (integral_eq_zero_iff_of_nonneg (fun z => (p z).nn i) (hm.integ ν i)).mp
      ((h i).trans he.symm)
    filter_upwards [hh] with z hz hi
    exact False.elim (hi.ne' hz)
  exact Eventually.of_forall (fun _ _ => he)

theorem Average.expectation (h : Average ν p r) (hm : Kernel p) (f : X → ℝ) :
    (∫ z, (p z).E f ∂ν) = r.E f := by
  unfold Dist.E
  rw [integral_finsetSum _ (fun i _ => (hm.integ ν i).mul_const _)]
  simp only [integral_mul_const, show ∀ i, (∫ z, p z i ∂ν) = r i from h]

theorem Average.entropy (h : Average ν p r) (hm : Kernel p) :
    (∫ z, (p z).H ∂ν) ≤ r.H := by
  rw [Dist.H_eq r,← h.expectation hm]
  exact integral_mono_ae (Dist.int_entropy _ hm) (hm.cost _ _)
    ((h.ae hm).mono fun z hz => (p z).support_cross r hz)

/-- Conditional data processing for an arbitrary (possibly nonatomic)
seed. The output alphabet is finite. -/
theorem Average.data (h : Average ν p r) (hm : Kernel p) (g : X → Y) :
    (r.image g).H - (∫ z, ((p z).image g).H ∂ν) ≤ r.H - (∫ z, (p z).H ∂ν) := by
  have he := integral_mono_ae
    ((Dist.int_entropy ν hm).sub (Dist.int_entropy ν (hm.project g))) (hm.cost ν (cross r g))
    ((h.ae hm).mono fun z hz => conditional_cross (p z) r g hz)
  simp only [Pi.sub_apply] at he
  rw [integral_sub (Dist.int_entropy ν hm) (Dist.int_entropy ν (hm.project g)),
    h.expectation hm,cross_self] at he
  linarith

end
end Bethe.Reveal
