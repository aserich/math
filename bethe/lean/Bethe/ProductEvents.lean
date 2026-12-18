module
public import Bethe.ForcePair

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

section
variable {A I J : Type} [MeasurableSpace A] [Fintype I]

def cyl (f : I → J) (S : I → Set A) : Set (J → A) := {y | ∀ i, y (f i) ∈ S i}

theorem cyl_meas (f : I → J) {S : I → Set A} (h : ∀ i, MeasurableSet (S i)) :
    MeasurableSet (cyl f S) := by
  simp only [cyl,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (f i) (h i)

theorem product_prob (μ : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)] {f : I → J}
    (hi : Function.Injective f) {S : I → Set A} (h : ∀ i, MeasurableSet (S i)) :
    (Measure.infinitePi μ).real (cyl f S) = ∏ i, (μ (f i)).real (S i) := by
  have hm : MeasurePreserving (fun z : J → A => z ∘ f)
      (Measure.infinitePi μ) (Measure.infinitePi (fun i => μ (f i))) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply (f i)),
      Measure.map_infinitePi_infinitePi_of_inj hi⟩
  have he : cyl f S = (fun z : J → A => z ∘ f) ⁻¹' Set.univ.pi S := by
    ext z; simp [cyl,Set.mem_pi]
  rw [he,hm.measureReal_preimage (MeasurableSet.univ_pi h).nullMeasurableSet,measureReal_def,
    ← coe_univ,Measure.infinitePi_pi _ (fun i _ => h i),ENNReal.toReal_prod]
  rfl

theorem single_prob [MeasurableSingletonClass A] [Fintype A] (a : A) :
    (equiprobable A).real {a} = (Fintype.card A:ℝ)⁻¹ := by
  rw [measureReal_def,equiprobable,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one,
    ENNReal.toReal_inv,ENNReal.toReal_natCast]

end

section
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
  [Fintype A] {ν : Measure B} [IsProbabilityMeasure ν]

/-- Disintegrate over the finite wire space. -/
theorem sum_slices {S : Set (A × B)} (hs : MeasurableSet S) :
    ((equiprobable A).prod ν).real S =
      (∑ a, ν.real (Prod.mk a ⁻¹' S)) / (Fintype.card A:ℝ) := by
  rw [measureReal_def,Measure.prod_apply hs,equiprobable_lin,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    div_eq_inv_mul]
  rfl

theorem slices_meas {S : Set (A × B)} (h : ∀ a, MeasurableSet (Prod.mk a ⁻¹' S)) :
    MeasurableSet S := by
  have he : S = ⋃ a, ({a} : Set A) ×ˢ (Prod.mk a ⁻¹' S) := by
    ext ⟨a,b⟩; simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (h a)

theorem uniform_slices {S : Set (A × B)} (hs : MeasurableSet S) (p : A → Prop)
    (x : ℝ) (h : ∀ a, ν.real (Prod.mk a ⁻¹' S) = if p a then x else 0) :
    ((equiprobable A).prod ν).real S = (equiprobable A).real {a | p a} * x := by
  rw [sum_slices hs,uniform_real]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]

end
end
end Bethe.CM
