module
public import Bethe.SeedResample

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

variable [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (ν : Measure A) [IsProbabilityMeasure ν]


def hit (x y : X) := if x = y then (1:ℝ) else 0

variable {f : A → X}

theorem hit_meas (hf : Measurable f) (y : X) : Measurable fun z => hit (f z) y :=
  (show Measurable fun x => hit x y from .of_discrete).comp hf

theorem hit_int (hf : Measurable f) (y : X) : Integrable (fun z => hit (f z) y) ν :=
  int_bound (hit_meas hf y) (L:=1) fun z => by unfold hit;split <;> simp

/-- Finite output distribution under the indicated probability measure. -/
def law (hf : Measurable f) : Dist X :=
  ⟨fun y => ∫ z, hit (f z) y ∂ν,
    fun _ => integral_nonneg (fun _ => by unfold hit;split <;> simp),
    by
      rw [← integral_finsetSum _ (fun y _ => hit_int ν hf y)]
      simp [hit]⟩

theorem law_kernel {g : B → A → X} (h : Measurable (Function.uncurry g))
    (hg : ∀ b, Measurable (g b)) : Kernel (fun b => law ν (hg b)) := by
  intro i
  exact ((hit_meas h i).stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

theorem law_E (hf : Measurable f) (g : X → ℝ) :
    (law ν hf).E g = ∫ z, g (f z) ∂ν := by
  change (∑ i, (∫ z, hit (f z) i ∂ν)*g i) = _
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (hit_int ν hf i).mul_const (g i))]
  simp [hit,ite_mul]

theorem law_map (hf : Measurable f) (g : X → Y) (hg : Measurable (g ∘ f)) :
    law ν hg = (law ν hf).image g := by
  apply Dist.ext_E
  intro r; rw [Dist.image_E,law_E,law_E];rfl

theorem law_const {a : X} (hf : Measurable f) (h : ∀ z, f z = a) : (law ν hf).H = 0 := by
  change (∑ i, negMulLog (∫ z, hit (f z) i ∂ν)) = _
  simp only [h,integral_const,probReal_univ,one_smul]
  apply sum_eq_zero
  intro i _
  unfold hit;split <;> simp

theorem law_eq {g : A → X} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ z, f z = g z) : law ν hf = law ν hg := by
  have he := funext h
  subst g; rfl

theorem law_change {μ : Measure B} [IsProbabilityMeasure μ] {g : B → X} {r : A → B}
    (hr : MeasurePreserving r ν μ) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ z, f z = g (r z)) : law ν hf = law μ hg := by
  apply Dist.ext
  intro i
  refine Eq.trans ?_ (GW.expectation hr (hit_meas hg i))
  change (∫ z, hit (f z) i ∂ν) = _
  simp only [h]

end
end Bethe.Reveal
