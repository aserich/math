module
public import Bethe.ProjectionMean
public import Bethe.GWDrift

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]


open GW
variable {I A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

def unzip (i : I) (z : I → A) : A × ({j : I // j ≠ i} → A) := (z i, fun j => z j)

def put (i : I) (z : A × ({j : I // j ≠ i} → A)) (j : I) : A :=
  if h : j = i then z.1 else z.2 ⟨j,h⟩

theorem put_m (i : I) : Measurable (put (A:=A) i) := by
  apply Measurable.of_eval; intro j
  by_cases h : j = i
  · simpa only [put,dite_eq_left h] using
      (measurable_fst : Measurable (Prod.fst : A × ({j : I // j ≠ i} → A) → A))
  simpa only [put,dite_eq_right h,Function.comp_def] using
    ((measurable_pi_apply ⟨j,h⟩).comp
      (measurable_snd : Measurable (Prod.snd : A × ({j : I // j ≠ i} → A) → _)))

theorem put_law (i : I) :
    MeasurePreserving (put i) (ν.prod (copies {j : I // j ≠ i} ν)) (copies I ν) := by
  have he : MeasurePreserving (unzip i) (copies I ν) (ν.prod (copies {j : I // j ≠ i} ν)) :=
    GW.split ν i (g:=Subtype.val) (fun j => j.property) Subtype.val_injective
  refine ⟨put_m _,?_⟩
  rw [← he.map_eq,Measure.map_map (put_m _) he.measurable]
  have hid : put (A:=A) i ∘ unzip i = id := by
    funext z j
    by_cases h : j = i <;> simp [put,unzip,h]
  rw [hid,Measure.map_id]

def refresh (i : I) (z : (I → A) × A) := Function.update z.1 i z.2

theorem refresh_law (i : I) :
    MeasurePreserving (refresh i) ((copies I ν).prod ν) (copies I ν) := by
  have he : MeasurePreserving (fun z : I → A => fun j : {j : I // j ≠ i} => z j)
      (copies I ν) (copies {j : I // j ≠ i} ν) :=
    ⟨Measurable.of_eval (fun j => measurable_pi_apply j.val),
      Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective⟩
  have hh := (put_law ν i).comp (((MeasurePreserving.id ν).prod he).comp
    (GW.swapped (copies I ν) ν))
  have eq : refresh (A:=A) i = put i ∘
      Prod.map (id : A → A) (fun z : I → A => fun j : {j : I // j ≠ i} => z j) ∘
      Prod.swap := by
    funext z j
    by_cases h : j = i <;> simp [put,refresh,h]
  rw [eq]; exact hh

theorem average_refresh (i : I) {f : (I → A) → ℝ} (hm : Measurable f)
    (hi : Integrable f (copies I ν)) :
    (∫ z, (∫ a, f (Function.update z i a) ∂ν) ∂copies I ν) =
      ∫ z, f z ∂copies I ν := by
  have he := refresh_law ν i
  exact (integral_prod (f ∘ refresh i) (he.integrable_comp_of_integrable hi)).symm.trans
    (GW.expectation he hm)

end
end Bethe.Reveal
