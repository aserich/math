module
public import Bethe.Address

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open ProbabilityTheory

variable {A B C I J : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Countably many independent copies. -/
def copies (I : Type) (μ : Measure A) [IsProbabilityMeasure μ] : Measure (I → A) :=
  Measure.infinitePi (fun _ => μ)

instance copies_prob : IsProbabilityMeasure (copies I μ) := by unfold copies; infer_instance

theorem single (μ : Measure A) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun z : I → A => z i) (copies I μ) μ :=
  ⟨measurable_pi_apply i,Measure.infinitePi_map_eval (fun _ => μ) i⟩

theorem run {f : A → B} (h : MeasurePreserving f μ ν) (I : Type) :
    MeasurePreserving (fun z : I → A => f ∘ z) (copies I μ) (copies I ν) := by
  refine ⟨Measurable.of_eval (fun i => h.measurable.comp (measurable_pi_apply i)),?_⟩
  simpa only [copies,Function.comp_def,h.map_eq] using Measure.infinitePi_map_pi (fun _ : I => μ) (f:=fun _ => f)
    (fun _ => h.measurable)

theorem split (μ : Measure A) [IsProbabilityMeasure μ] (i : I) {g : J → I}
    (hi : ∀ j, g j ≠ i) (hg : Function.Injective g) :
    MeasurePreserving (fun z : I → A => (z i, z ∘ g)) (copies I μ) (μ.prod (copies J μ)) := by
  have ha := single μ i
  have hb : MeasurePreserving (fun z : I → A => z ∘ g) (copies I μ) (copies J μ) :=
    ⟨Measurable.of_eval (fun j => measurable_pi_apply (g j)),Measure.map_infinitePi_infinitePi_of_inj hg⟩
  have hh : iIndepFun (fun (t : I) (z : I → A) => z t) (copies I μ) :=
    iIndepFun_infinitePi (P:=fun _ => μ) (X:=fun _ z => z) fun _ => measurable_id
  have hd : Disjoint {i} (Set.range g) := Set.disjoint_singleton_left.mpr
    (by rintro ⟨j,e⟩;exact hi j e)
  have he := hh.indepFun_set _ _ hd measurable_pi_apply
  have hm := he.comp (measurable_pi_apply (⟨i,rfl⟩ : ({i} : Set I)))
    (Measurable.of_eval fun j : J => measurable_pi_apply (⟨g j,j,rfl⟩ : Set.range g))
  refine ⟨ha.measurable.prodMk hb.measurable,?_⟩
  rw [IndepFun.map_prod_eq_prod_map_map ha.measurable.aemeasurable hb.measurable.aemeasurable hm,
    ha.map_eq,hb.map_eq]

theorem regroup (I J : Type) (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : I × J → A => fun i j => z (i,j))
      (copies (I × J) μ) (copies I (copies J μ)) :=
  ⟨Measurable.of_eval (fun i => Measurable.of_eval (fun j => measurable_pi_apply (i,j))),
    Measure.infinitePi_map_curry (fun _ _ => μ)⟩

theorem swapped (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap,Measure.prod_swap⟩

theorem rot (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : A × B × C => (z.2.1,z.1,z.2.2)) (μ.prod (ν.prod ρ))
      (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp (((swapped μ ν).prod (MeasurePreserving.id ρ)).comp
    ((measurePreserving_prodAssoc μ ν ρ).symm _))

end
end Bethe.GW
